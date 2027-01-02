#!/usr/bin/env python3
"""Numbers against the theorems, with code that does not use Lean.

The constants of the library are written again here by hand, and each bound is compared with random
cases: simplices, polynomials, matrices, a mesh of the unit square. For every theorem the largest
ratio between the two sides is printed: above one the statement, or its constant, is wrong; `sharp`
marks the ones that must reach one.
"""
import functools
import itertools
import math
import sys
from fractions import Fraction

import numpy as np

rng = np.random.default_rng(0)
fact, norm = math.factorial, np.linalg.norm
failed = False


def report(name, ratios, sharp=False):
    """`ratios`: left side over right side of the inequality `name`."""
    global failed
    top = max(ratios)
    ok = top <= 1 + 1e-9 and (not sharp or top > 1 - 1e-9)
    failed |= not ok
    print(f"{'ok  ' if ok else 'FAIL'} {name:36} {top:.6f}{'  sharp' if sharp else ''}")


# --- simplices ---------------------------------------------------------------------------------
def quadrature(d, m=8):
    """Barycentric points and weights with sum one on a simplex of dimension `d`."""
    x, w = np.polynomial.legendre.leggauss(m)
    x, w = (x + 1) / 2, w / 2
    points, weights = [], []
    for idx in itertools.product(range(m), repeat=d):
        lam, rest, weight = [], 1.0, 1.0
        for k, i in enumerate(idx):
            lam.append(rest * x[i])
            weight *= w[i] * (1 - x[i]) ** (d - 1 - k)
            rest *= 1 - x[i]
        points.append([rest, *lam])
        weights.append(weight)
    return np.array(points), np.array(weights) * fact(d)


QUAD = {d: quadrature(d) for d in range(4)}


class Simplex:
    def __init__(self, d, b=None):
        self.d, self.b = d, rng.normal(size=(d + 1, d)) if b is None else b
        # coordinates: `lam_i(x) = g[i] @ x + c[i]`
        inv = np.linalg.inv(np.column_stack([self.b, np.ones(d + 1)]))
        self.g, self.c = inv[:d].T, inv[d]
        self.h = max(norm(p - q) for p in self.b for q in self.b)
        self.sum_g = norm(self.g, axis=1).sum()  # sum of the inverse heights
        self.energy = (self.g**2).sum()

    def avg(self, f):
        lam, w = QUAD[self.d]
        return sum(wi * np.asarray(f(li @ self.b)) for li, wi in zip(lam, w))

    def face_avg(self, i, f):
        lam, w = QUAD[self.d - 1]
        face = np.delete(self.b, i, axis=0)
        return sum(wi * np.asarray(f(li @ face)) for li, wi in zip(lam, w))

    def lam(self, x):
        return self.g @ x + self.c

    def grad_prod(self, x, idx):
        """Gradient of the product of the coordinates `idx`."""
        lam = self.lam(x)
        return sum(np.prod([lam[j] for j in idx if j != i]) * self.g[i] for i in idx)

    def points(self, m=40):
        return np.vstack([rng.dirichlet(np.full(self.d + 1, 0.5), m) @ self.b, self.b])


def simplices(dims=(1, 2, 3), m=25):
    for d in dims:
        for _ in range(m):
            yield Simplex(d)


class Quadratic:
    """Random vector field with `p` components of degree two; `lip`: Lipschitz constant of its
    derivative, from below, so that the test is not weaker."""

    def __init__(self, d, p):
        a = rng.normal(size=(p, d, d))
        self.hess, self.a, self.c = a + a.transpose(0, 2, 1), rng.normal(size=(p, d)), rng.normal(size=p)
        e = rng.normal(size=(400, d))
        e /= norm(e, axis=1)[:, None]
        self.lip = max(norm(self.hess @ v, 2) for v in e)

    def __call__(self, x):
        return (self.hess @ x) @ x / 2 + self.a @ x + self.c

    def grad(self, x):
        return self.hess @ x + self.a


def linear_fit(s, conditions, p):
    """The affine field `x -> m x + c` with `p` components that satisfies the linear `conditions`:
    pairs of a functional on fields and its value."""
    d = s.d
    basis = [(np.outer(ek, ej), np.zeros(p)) for ek in np.eye(p) for ej in np.eye(d)]
    basis += [(np.zeros((p, d)), ek) for ek in np.eye(p)]
    fields = [lambda x, m=m, c=c: m @ x + c for m, c in basis]
    matrix = np.array([[ell(f) for f in fields] for ell, _ in conditions])
    z = np.linalg.lstsq(matrix, np.array([v for _, v in conditions]), rcond=None)[0]
    m = sum(zi * mi for zi, (mi, _) in zip(z, basis))
    c = sum(zi * ci for zi, (_, ci) in zip(z, basis))
    return lambda x: m @ x + c, m


# --- averages and bubbles ------------------------------------------------------------------------
report("simplexAverage_bubble", [
    abs(s.avg(lambda x: np.prod(s.lam(x))) - fact(s.d) / fact(2 * s.d + 1)) * 1e12
    for s in simplices(m=3)])


def poincare_constant(d):
    return math.log(2) if d == 1 else (2 ** (d - 1) - 1) / (d - 1)


def poincare(s):
    u = Quadratic(s.d, 2)
    mean = s.avg(u)
    return s.avg(lambda x: norm(u(x) - mean) ** 2) / (
        poincare_constant(s.d) * s.h**2 * s.avg(lambda x: norm(u.grad(x), 2) ** 2))


report("poincare_simplex", map(poincare, simplices()))


def mini(s):
    n, u = s.d - 1, Quadratic(s.d, s.d)
    const = 2**n * fact(2 * (n + 1) + 1) ** 2 / (fact(n + 1) * fact(3 * (n + 1)))
    bubble = fact(s.d) / fact(2 * s.d + 1)
    left = s.avg(lambda x: norm(s.grad_prod(x, range(s.d + 1))) ** 2) * norm(s.avg(u) / bubble) ** 2
    return left / (const * s.energy * s.avg(lambda x: norm(u(x)) ** 2))


report("miniCorrection_energy_le", map(mini, simplices()))


def bernardi_raugel(s):
    n, d, u = s.d - 2, s.d, Quadratic(s.d, s.d)
    const = (n + 3) * (fact(n + 2) * 2**n / fact(3 * n + 4)) * (fact(2 * n + 3) / fact(n + 1)) ** 2
    nu, ell = (v / norm(v, axis=1)[:, None] for v in rng.normal(size=(2, d + 1, d)))
    e = [fact(2 * n + 3) / fact(n + 1) * s.face_avg(i, lambda x: ell[i] @ u(x)) for i in range(d + 1)]
    faces = [[j for j in range(d + 1) if j != i] for i in range(d + 1)]
    left = s.avg(lambda x: norm(sum(
        e[i] * np.outer(nu[i], s.grad_prod(x, faces[i])) for i in range(d + 1))) ** 2)
    right = sum(s.face_avg(i, lambda x: norm(u(x)) ** 2) for i in range(d + 1))
    return left / (const * s.energy * right)


report("brCorrection_energy_le", map(bernardi_raugel, simplices((2, 3))))


# --- interpolation -------------------------------------------------------------------------------
def p1(s):
    u = Quadratic(s.d, 2)
    at = np.array([u(p) for p in s.b])
    return max(norm(s.lam(x) @ at - u(x)) for x in s.points()) / (
        u.lip / 4 * (1 - 1 / (s.d + 1)) * s.h**2)


report("norm_sub_p1Interp_le", map(p1, simplices()))
# the regular triangle with |x|^2: the bound is reached in the centroid
t = Simplex(2, np.array([[0, 0], [1, 0], [0.5, math.sqrt(3) / 2]]))
m = t.b.mean(axis=0)
report("norm_sub_p1Interp_le, regular", [
    ((t.b**2).sum(axis=1).mean() - m @ m) / (2 / 4 * (1 - 1 / 3) * t.h**2)], sharp=True)


def crouzeix_raviart(s):
    u, n = Quadratic(s.d, 2), s.d - 1
    vh, m = linear_fit(s, [(lambda f, i=i, k=k: s.face_avg(i, lambda x: f(x)[k]),
                            s.face_avg(i, u)[k]) for i in range(s.d + 1) for k in range(2)], 2)
    pts = s.points()
    return (max(norm(vh(x) - u(x)) for x in pts) / ((2 * n + 1) * (u.lip / 2 * s.h**2)),
            max(norm(m - u.grad(x), 2) for x in pts) / (u.lip * s.h))


cr = [crouzeix_raviart(s) for s in simplices()]
report("norm_crInterp_sub_le", [r[0] for r in cr])
report("norm_crInterp_linear_sub_le", [r[1] for r in cr])


def raviart_thomas(s):
    a = rng.normal(size=(s.d, s.d))
    flux = [-s.g[i] @ s.face_avg(i, lambda x: a @ x) for i in range(s.d + 1)]
    return max(norm(sum(f * (x - p) for f, p in zip(flux, s.b)) - a @ x) for x in s.points()) / (
        norm(a, 2) * s.h**2 * s.sum_g)


report("norm_rt0Interp_sub_le", map(raviart_thomas, simplices()))


def bdm(s):
    u = Quadratic(s.d, s.d)
    dofs = [(lambda f, i=i, j=j: s.face_avg(i, lambda x: s.lam(x)[j] * (s.g[i] @ f(x))))
            for i in range(s.d + 1) for j in range(s.d + 1) if i != j]
    vh, _ = linear_fit(s, [(ell, ell(u)) for ell in dofs], s.d)
    return max(norm(vh(x) - u(x)) for x in s.points()) / (
        s.d**2 * (u.lip / 2) * s.h**3 * s.sum_g)


report("norm_bdm1Interp_sub_le", map(bdm, simplices((1, 2, 3), 8)))


def nedelec(s):
    a, d = rng.normal(size=(s.d, s.d)), s.d
    skew = [np.outer(e, f) - np.outer(f, e) for e, f in itertools.combinations(np.eye(d), 2)]
    fields = [lambda x, e=e: e for e in np.eye(d)] + [lambda x, w=w: w @ x for w in skew]
    edges = list(itertools.combinations(s.b, 2))
    matrix = np.array([[f((p + q) / 2) @ (q - p) for f in fields] for p, q in edges])
    z = np.linalg.solve(matrix, [(a @ (p + q) / 2) @ (q - p) for p, q in edges])
    return max(norm(sum(zi * f(x) for zi, f in zip(z, fields)) - a @ x) for x in s.points()) / (
        norm(a, 2) * s.h**2 * s.sum_g)


report("norm_nedelecInterp_sub_le", map(nedelec, simplices()))


def regge(s):
    d = s.d
    a = rng.normal(size=(d, d, d))
    a = a + a.transpose(1, 0, 2)  # the metric `g(x) = a x`
    basis = [np.outer(e, f) + np.outer(f, e)
             for e, f in itertools.combinations_with_replacement(np.eye(d), 2)]
    edges = list(itertools.combinations(s.b, 2))
    matrix = np.array([[(q - p) @ m @ (q - p) for m in basis] for p, q in edges])
    z = np.linalg.solve(matrix, [(q - p) @ (a @ ((p + q) / 2)) @ (q - p) for p, q in edges])
    gh = sum(zi * m for zi, m in zip(z, basis))
    v = rng.normal(size=(400, d))
    lip = max(norm(a @ (w / norm(w)), 2) for w in v)
    return max(norm(gh - a @ x, 2) for x in s.points()) / (lip * s.h**3 / 2 * s.sum_g**2)


report("norm_reggeInterp_sub_le", map(regge, simplices()))


# --- quasi-interpolation on a mesh of the unit square ---------------------------------------------
def quasi_interpolation(m):
    p = np.array([[i / m, j / m] for i in range(m + 1) for j in range(m + 1)])
    inside = ((p > 1e-9) & (p < 1 - 1e-9)).all(axis=1)
    p[inside] += rng.uniform(-0.2, 0.2, (inside.sum(), 2)) / m
    at = lambda i, j: i * (m + 1) + j
    cells = [c for i in range(m) for j in range(m) for c in (
        [at(i, j), at(i + 1, j), at(i, j + 1)], [at(i + 1, j + 1), at(i + 1, j), at(i, j + 1)])]
    s = [Simplex(2, p[c]) for c in cells]
    area = [abs(np.linalg.det(t.b[1:] - t.b[0])) / 2 for t in s]
    star = [[k for k, c in enumerate(cells) if a in c] for a in range(len(p))]
    near = [{k for a in c for k in star[a]} for c in cells]
    size = max(map(len, star))
    h = [max(s[k].h for k in near[i]) for i in range(len(s))]
    rho = max(area[i] / area[k] for i in range(len(s)) for k in near[i])
    gamma = max(t.energy * h[i] ** 2 for i, t in enumerate(s))
    freq = rng.integers(1, 4, 2) * math.pi
    u = lambda x: np.sin(freq[0] * x[0]) * np.sin(freq[1] * x[1])
    grad = lambda x: np.array([freq[0] * np.cos(freq[0] * x[0]) * np.sin(freq[1] * x[1]),
                               freq[1] * np.sin(freq[0] * x[0]) * np.cos(freq[1] * x[1])])
    node = [s[rng.choice(star[a])].avg(u) if inside[a] else 0.0 for a in range(len(p))]
    values = [np.array([node[a] for a in c]) for c in cells]
    energy = sum(w * t.avg(lambda x: norm(grad(x)) ** 2) for w, t in zip(area, s))
    left = sum(w * norm(v @ t.g) ** 2 for w, t, v in zip(area, s, values))
    error = sum(w * t.energy * t.avg(lambda x: (u(x) - v @ t.lam(x)) ** 2)
                for w, t, v in zip(area, s, values))
    n = 1
    return (left / (4 * gamma * rho * size**2 * (n + 2) / (n + 1) ** 2 * energy),
            error / (gamma * (2 * poincare_constant(2) + 8 * rho * size**2 / (n + 1) ** 2) * energy))


quasi = [quasi_interpolation(m) for m in (2, 4, 6)]
report("sum_quasiInterp_linear_sq_le", [r[0] for r in quasi])
report("sum_quasiInterp_error_sq_le", [r[1] for r in quasi])


# --- quadrature ----------------------------------------------------------------------------------
def rules(f, primitive, second, fourth, a, h, count):
    """Errors over the bounds; `second` and `fourth` bound the derivatives."""
    x = a + h * np.arange(count + 1)
    mid, exact, length = (x[1:] + x[:-1]) / 2, primitive(x[-1]) - primitive(a), count * h
    return (abs(exact - h * f(mid).sum()) / (second / 24 * length * h**2),
            abs(exact - h * (f(x[1:]) + f(x[:-1])).sum() / 2) / (second / 12 * length * h**2),
            abs(exact - h / 6 * (f(x[1:]) + 4 * f(mid) + f(x[:-1])).sum())
            / (fourth / 2880 * length * h**4))


waves = []
for _ in range(50):
    w, s0 = rng.uniform(0.5, 6), rng.uniform(0, 6)
    waves.append(rules(lambda t: np.sin(w * t + s0), lambda t: -np.cos(w * t + s0) / w, w**2, w**4,
                       rng.normal(), rng.uniform(0.05, 0.5), 7))
report("midpoint, composite", [r[0] for r in waves])
report("trapezoid, composite", [r[1] for r in waves])
report("norm_integral_sub_composite_simpson_le", [r[2] for r in waves])
square = rules(lambda t: t**2, lambda t: t**3 / 3, 2, 1, 0.3, 0.2, 5)
report("midpoint, parabola", [square[0]], sharp=True)
report("trapezoid, parabola", [square[1]], sharp=True)
report("Simpson, fourth power", [
    rules(lambda t: t**4, lambda t: t**5 / 5, 1, 24, 0.3, 0.2, 5)[2]], sharp=True)


# --- matrices ------------------------------------------------------------------------------------
def spd(n):
    q = np.linalg.qr(rng.normal(size=(n, n)))[0]
    return q @ np.diag(rng.uniform(0.1, 5, n)) @ q.T


def matrices(n):
    a, x = rng.normal(size=(n, n)), rng.normal(size=n)
    cond, b = np.linalg.cond(a, 2), a @ x
    e = rng.normal(size=(n, n))
    e *= rng.uniform(0, 0.9) / (cond * norm(e, 2)) * norm(a, 2)
    db = rng.normal(size=n) * 0.1
    dx = np.linalg.solve(a + e, b + db) - x
    eps, y = norm(e, 2) / norm(a, 2), x + rng.normal(size=n)
    yield norm(dx) / norm(x) / (cond / (1 - cond * eps) * (norm(db) / norm(b) + eps))
    yield norm(b - a @ y) / norm(b) / cond / (norm(y - x) / norm(x))
    s = spd(n)
    lo, hi = np.linalg.eigvalsh(s)[[0, -1]]
    yield norm(np.eye(n) - 2 / (lo + hi) * s, 2) / ((hi - lo) / (hi + lo))
    r = s @ x
    z = x - (r @ r) / (r @ s @ r) * r
    yield (z @ s @ z) / (((hi - lo) / (hi + lo)) ** 2 * (x @ s @ x))
    d, v = rng.normal(size=n), rng.normal(size=(n, n))
    pert = rng.normal(size=(n, n)) * 0.1
    mu = np.linalg.eigvals(v @ np.diag(d) @ np.linalg.inv(v) + pert)
    # the coordinates have the maximum norm
    yield max(min(abs(d - t)) for t in mu) / (
        np.linalg.cond(v, np.inf) * norm(pert, np.inf))


table = list(zip(*(matrices(n) for n in rng.integers(2, 8, 200))))
for i, (name, sharp) in enumerate([
        ("relative_error_le", False), ("residual_le_relative_error", False),
        ("norm_one_sub_optimal_smul_le", True), ("steepest_descent_energy_le", False),
        ("bauer_fike", False)]):
    report(name, table[i], sharp)
k = np.diag([1.0, 9.0])
x = np.array([9.0, 1.0])  # the worst start of the steepest descent
r = k @ x
z = x - (r @ r) / (r @ k @ r) * r
report("steepest_descent, worst start", [(z @ k @ z) / (0.8**2 * (x @ k @ x))], sharp=True)

# --- variational inequalities --------------------------------------------------------------------
def signs(n):
    return (np.array(z) for z in itertools.product((False, True), repeat=n))


def obstacle(a, f, psi):
    """`u >= psi`, by all the contact sets."""
    for z in signs(len(f)):
        m = np.where(z[:, None], np.eye(len(f)), a)
        u = np.linalg.solve(m, np.where(z, psi, f))
        if (u >= psi - 1e-12).all() and (a @ u - f >= -1e-12)[z].all():
            return u


def penalized(a, f, eps):
    """`a u - max(0, -u) / eps = f`, by all the signs."""
    for z in signs(len(f)):
        u = np.linalg.solve(a + np.diag(z / eps), f)
        if ((u <= 1e-12) == z).all() or (np.abs(u[(u <= 0) != z]) < 1e-12).all():
            return u


def inequality(n):
    m = rng.normal(size=(n, n))
    a = spd(n) + m - m.T
    alpha, big = np.linalg.eigvalsh((a + a.T) / 2)[0], norm(a, 2)
    f, g, psi, x = rng.normal(size=(4, n))
    u, v, w = obstacle(a, f, 0 * f), obstacle(a, g, 0 * f), obstacle(a, f, psi / 10)
    c = big**2 / alpha * rng.uniform(0.6, 3)
    q, start = math.sqrt(1 - 2 * alpha / c + (big / c) ** 2), norm(x - u)
    steps = []
    for k in range(1, 6):
        x = np.maximum(x - (a @ x - f) / c, 0)
        steps.append(norm(x - u) / (q**k * start))
    r, vh, vk = a @ u - f, np.maximum(u, psi / 10), np.maximum(w, 0)
    eps = 10 ** rng.uniform(-3, 1)
    p = penalized(a, f, eps)
    return (norm(u - v) / (norm(f - g) / alpha), max(steps),
            alpha * norm(u - w) ** 2 / (
                big * norm(u - w) * norm(u - vh) + r @ (vh - u) + r @ (vk - w) + 1e-12),
            norm(u - p) / (math.sqrt(eps / (4 * alpha)) * norm(r) + 1e-12),
            norm(np.minimum(p, 0)) / (eps * norm(r) + 1e-12))


cases = [inequality(4) for _ in range(200)]
for i, name in enumerate(("IsVISolution.norm_sub_le", "IsVISolution.iterate_error",
                          "IsVISolution.falk", "penalty_error", "penalty_error, constraint")):
    report(name, [r[i] for r in cases])
report("penalty_error, one unknown", [
    abs(0 - penalized(np.array([[a]]), np.array([-1.0]), 1 / a)[0]) / math.sqrt(1 / a / (4 * a))
    for a in (0.5, 1, 7)], sharp=True)

# --- regularization and optimal control ----------------------------------------------------------
def regularized(t, d, beta, u0, low=0.0):
    """Minimum of `|t v - d|^2 / 2 + beta / 2 |v - u0|^2` for `v >= low`."""
    n = t.shape[1]
    return obstacle(t.T @ t + beta * np.eye(n), t.T @ d + beta * u0, np.full(n, low))


def tikhonov():
    t, beta = rng.normal(size=(5, 3)) * rng.uniform(0.01, 2, 3), 10 ** rng.uniform(-3, 1)
    d, e, s, noise = rng.normal(size=(4, 5))
    u0 = rng.normal(size=3)
    u, w = regularized(t, d, beta, u0), regularized(t, e, beta, u0)
    # the exact solution `x` satisfies the source condition with `s`
    x = np.maximum(rng.normal(size=3), 0)
    guess = x - t.T @ s - (x == 0) * rng.uniform(0, 1, 3)
    delta, root = norm(noise), math.sqrt(beta)
    v = regularized(t, t @ x + noise, beta, guess)
    best = regularized(t, t @ x + noise, delta / norm(s), guess)
    less = regularized(t, d, beta / rng.uniform(1, 10), u0)
    return (norm(t @ (u - w)) / norm(d - e), norm(u - w) / (norm(d - e) / (2 * root)),
            norm(v - x) / (delta / (2 * root) + root / 2 * norm(s)),
            norm(t @ (v - x)) / (delta + beta * norm(s)),
            norm(best - x) / math.sqrt(delta * norm(s)),
            norm(less - u) ** 2 / (norm(less - u0) ** 2 - norm(u - u0) ** 2 + 1e-12))


table = [tikhonov() for _ in range(300)]
for i, name in enumerate(("IsTikhonov.sub_le, image", "IsTikhonov.sub_le", "IsTikhonov.error_le",
                          "IsTikhonov.error_le, image", "IsTikhonov.error_optimal",
                          "IsTikhonov.sq_sub_le")):
    report(name, [r[i] for r in table])
report("IsTikhonov.sub_le, one unknown", [
    b * 3 / (b**2 + b**2) / (3 / (2 * b)) for b in (0.1, 1, 4)], sharp=True)


def control(a, b, c, f, z, beta, q, low=0.0):
    """Control, state, adjoint state, with the states in the range of `q`."""
    s = q @ np.linalg.solve(q.T @ a @ q, q.T)
    u = regularized(c @ s @ b, z - c @ s @ f, beta, np.zeros(b.shape[1]), low)
    return (u, *states(a, b, c, f, z, q, u))


def states(a, b, c, f, z, q, u):
    y = q @ np.linalg.solve(q.T @ a @ q, q.T @ (f + b @ u))
    return y, q @ np.linalg.solve(q.T @ a.T @ q, q.T @ c.T @ (c @ y - z))


def discrete_control():
    m, beta = rng.normal(size=(6, 6)), 10 ** rng.uniform(-2, 1)
    a, b, c = spd(6) + m - m.T, rng.normal(size=(6, 3)), rng.normal(size=(4, 6))
    f, z = rng.normal(size=6), 3 * rng.normal(size=4)
    alpha, q = np.linalg.eigvalsh((a + a.T) / 2)[0], np.linalg.qr(rng.normal(size=(6, 4)))[0]
    u, y, p = control(a, b, c, f, z, beta, np.eye(6))
    uh, yh, ph = control(a, b, c, f, z, beta, q)
    ys, ps = states(a, b, c, f, z, q, u)
    delta, far = norm(b.T @ (p - ps)), lambda v: norm(v - q @ q.T @ v)
    nb, na, nc = norm(b, 2), norm(a, 2), norm(c, 2)
    # controls with another bound
    low = rng.uniform(-0.2, 0.2)
    uk, yk, _ = control(a, b, c, f, z, beta, q, low)
    wh, v, grad = np.maximum(u, low), np.maximum(uk, 0), beta * u + b.T @ p
    res, n, s = grad @ (wh - u) + grad @ (v - uk), norm(c @ (ys - yk)), norm(u - wh)
    left = beta * norm(u - uk) ** 2 + n**2
    return (norm(u - uh) / (delta / beta), norm(c @ (ys - yh)) / (delta / (2 * math.sqrt(beta))),
            norm(u - uh) / (nb * na / (alpha * beta) * (far(p) + nc**2 / alpha * far(y))),
            norm(y - yh) / (na / alpha * far(y) + nb / alpha * norm(u - uh)),
            left / (res + delta * norm(uk - wh) + beta * norm(u - uk) * s + nb * nc / alpha * n * s),
            left / (2 * res + 3 * delta**2 / beta + (3 * beta + (nb * nc / alpha) ** 2) * s**2))


table = [discrete_control() for _ in range(200)]
for i, name in enumerate(("error_variational, control", "error_variational, state",
                          "control_galerkin_error, control", "control_galerkin_error, state",
                          "IsOptimalitySystem.error_le", "IsOptimalitySystem.error_sq_le")):
    report(name, [r[i] for r in table])

# --- subspace corrections ------------------------------------------------------------------------
def corrections(n):
    """Overlapping blocks for a matrix of diffusion on a line, with the product of the energy."""
    k = rng.uniform(0.1, 3, n + 1)
    a = np.diag(k[1:] + k[:-1]) - np.diag(k[1:-1], 1) - np.diag(k[1:-1], -1)
    root = np.linalg.cholesky(a).T
    start = np.arange(0, n - 1, 2)
    blocks = [root[:, i : i + rng.integers(3, 5)] for i in start]
    return root, [np.linalg.qr(b)[0] for b in blocks]


def schwarz(n):
    root, q = corrections(n)
    one, proj, count = np.eye(n), [b @ b.T for b in q], len(q)
    total = sum(proj)
    near = max(sum(norm(b.T @ c) > 1e-9 for c in q) for b in q)
    # the best stable decomposition: least squares with all the bases together
    base = np.hstack(q)
    stable = np.linalg.eigvalsh(np.linalg.inv(base @ base.T))[-1]
    error = one
    for p in proj:
        error = (one - p) @ error
    # the constant of the identity: minimum of a quadratic form with `base @ c = v`
    where = np.repeat(np.arange(count), [b.shape[1] for b in q])
    parts = [proj[j] @ base @ np.diag(where >= j) for j in range(count)]
    form = sum(p.T @ p for p in parts)
    best = np.linalg.eigvalsh(np.linalg.inv(base @ np.linalg.inv(form) @ base.T))[-1]
    rate = norm(error, 2) ** 2
    cond = near * stable
    return (np.linalg.eigvalsh(total)[-1] / near,
            norm(one - 2 / (1 / stable + near) * total, 2) / ((cond - 1) / (cond + 1)),
            rate / (1 - 1 / (near**2 * stable)), rate / (1 - 1 / best), (1 - 1 / best) / rate)


table = [schwarz(n) for n in range(5, 25)]
for i, (name, sharp) in enumerate((
        ("inner_additiveSchwarz_le", False), ("norm_additive_richardson_le", False),
        ("norm_sq_correctionError_le", False), ("successive_iff", True),
        ("successive_iff, other direction", True))):
    report(name, [r[i] for r in table], sharp)


def two_grid(n):
    """Jacobi and the linear interpolation from the odd nodes, for diffusion on a line."""
    k = rng.uniform(0.3, 3, n + 1)
    a = np.diag(k[1:] + k[:-1]) - np.diag(k[1:-1], 1) - np.diag(k[1:-1], -1)
    d, one = np.diag(np.diag(a)), np.eye(n)
    w = np.array([np.maximum(0, 1 - abs(np.arange(n) - j) / 2) for j in range(1, n, 2)]).T
    energy, inv = np.linalg.cholesky(a).T, np.linalg.inv
    eta = np.linalg.eigvals(inv(d) @ a).real.max()
    omega = rng.uniform(0.2, 1.8) / eta
    sigma = omega * (2 - omega * eta)
    smooth, coarse = one - omega * inv(d) @ a, one - w @ inv(w.T @ a @ w) @ w.T @ a
    far = d - d @ w @ inv(w.T @ d @ w) @ w.T @ d
    size = lambda m: norm(energy @ m @ inv(energy), 2) ** 2
    largest = lambda m: np.linalg.eigvals(inv(a) @ m).real.max()
    return size(smooth @ coarse) / (1 - sigma / largest(far))


report("two_grid_post", [two_grid(n) for n in range(5, 25)])


def grid_variance(n):
    """A positive scheme on n consecutive points of a grid against upwind."""
    w, q = rng.dirichlet(np.ones(n)), np.arange(n) - rng.integers(n)
    z = w @ q
    return (z % 1) * (1 - z % 1) / (w @ (q - z) ** 2)


report("sum_fract_mul_le", [grid_variance(n) for n in list(range(2, 10)) * 5], sharp=True)

limiters = {
    "minmod": lambda r: np.maximum(0, np.minimum(1, r)),
    "superbee": lambda r: np.maximum(0, np.maximum(np.minimum(1, 2 * r), np.minimum(2, r))),
    "monotonizedCentral": lambda r: np.maximum(0, np.minimum((1 + r) / 2, np.minimum(2, 2 * r))),
    "vanLeer": lambda r: (r + abs(r)) / (1 + abs(r)),
}


def limited(limiter, n):
    """One step on a periodic grid: total variation and distance from Lax and Wendroff."""
    u, nu, back = rng.normal(size=n), rng.uniform(), lambda v: np.roll(v, 1)
    jump = np.roll(u, -1) - u
    step = lambda flux: u - nu * back(jump) - nu * (1 - nu) / 2 * (flux - back(flux))
    v, second = step(limiter(back(jump) / jump) * jump), abs(jump - back(jump))
    bound = nu * (1 - nu) / 2 * (second + back(second))
    return abs(np.roll(v, -1) - v).sum() / abs(jump).sum(), (abs(v - step(jump)) / bound).max()


for name, limiter in limiters.items():
    table = [limited(limiter, n) for n in range(5, 45)]
    report(f"sum_abs_limitedStep_le, {name}", [r[0] for r in table])
    report(f"abs_limitedStep_sub_laxWendroff_le, {name}", [r[1] for r in table])


def projected_relaxation(n):
    """One step of SOR with projection on random intervals against the factor for the energy."""
    q, b = np.linalg.qr(rng.normal(size=(n, n)))[0], 3 * rng.normal(size=n)
    a, omega = q @ np.diag(rng.uniform(0.5, 4, n)) @ q.T, rng.uniform(0.1, 1.9)
    low = rng.normal(size=n)
    up = low + rng.exponential(size=n)

    def sweep(x, omega):
        y = x.copy()
        for i in range(n):
            y[i] = np.clip(y[i] - omega / a[i, i] * (a[i] @ y - b[i]), low[i], up[i])
        return y

    s = x = rng.uniform(low, up)
    for _ in range(200):
        s = sweep(s, 1)
    y, p = sweep(x, omega), np.tril(a, -1) + np.diag(np.diag(a)) / omega
    m, d, gamma = np.linalg.eigvalsh(a)[0], np.diag(a).min(), norm(a - p, 2)
    energy = lambda v: v @ a @ v / 2 - b @ v
    factor = gamma**2 / (gamma**2 + (2 / omega - 1) * d * m)
    return ((energy(y) - energy(s)) / (factor * (energy(x) - energy(s))),
            m * norm(y - s) / (gamma * norm(y - x)))


table = [projected_relaxation(n) for n in list(range(1, 9)) * 4]
report("IsProjectedSORStep.energy_sub_le", [r[0] for r in table], sharp=True)
report("splitting_mul_norm_sub_le", [r[1] for r in table], sharp=True)


def alternating(n):
    """Alternating directions for two linear operators in dimensions `n` and `n - 1`."""
    def spd(k):
        q = np.linalg.qr(rng.normal(size=(k, k)))[0]
        return q @ np.diag(rng.uniform(0.3, 3, k)) @ q.T

    a, c, b = spd(n), spd(n - 1), rng.normal(size=(n - 1, n))
    f, r = rng.normal(size=n), rng.uniform(0.2, 4)
    u = np.linalg.solve(a + b.T @ c @ b, f)
    lam, one, sq = c @ b @ u, np.eye(n - 1), lambda v: v @ v
    alpha, (gamma, *_, big) = np.linalg.eigvalsh(a)[0], np.linalg.eigvalsh(np.kron(np.eye(2), c))

    def step(p, l, rho):
        v = np.linalg.solve(a + r * b.T @ b, f - b.T @ l + r * b.T @ p)
        q = np.linalg.solve(c + r * one, l + r * b @ v)
        return v, q, l + rho * (b @ v - q)

    # the sum of the errors, with the largest parameter
    rho = (1 + np.sqrt(5)) / 2 * r * rng.uniform(0.3, 1)
    v, p, l = step(rng.normal(size=n - 1), rng.normal(size=n - 1), rho)
    bound = sq(l - lam) / rho + r * sq(p - b @ u) + (rho - r) ** 2 / r * sq(b @ v - p)
    total = 0
    for _ in range(300):
        v, p, l = step(p, l, rho)
        total += 2 * alpha * sq(v - u) + 2 * gamma * sq(p - b @ u)
        total += (r + rho - rho**2 / r) * sq(b @ v - p)
    # the linear rate
    p, l = rng.normal(size=n - 1), rng.normal(size=n - 1)
    energy = lambda p, l: sq(l - lam) / r + r * sq(p - b @ u)
    first = energy(p, l)
    _, p, l = step(p, l, r)
    s = big**2 / r + r
    return total / bound, energy(p, l) / (s / (s + 2 * gamma) * first)


table = [alternating(n) for n in list(range(2, 8)) * 4]
report("admm_sum_le", [r[0] for r in table])
report("IsADMMStep.linear_le", [r[1] for r in table])


def elimination(n, kind):
    """Growth of the entries: bounded multipliers, dominance by columns or by rows, or spd."""
    a, g = rng.normal(size=(n, n)), rng.uniform(0.2, 2)
    if kind == "pivots":  # the matrix of Wilkinson, with some smaller multipliers
        a = np.eye(n) - np.tril(g * rng.choice([1, 1, 1, 1, 0.5], size=(n, n)), -1)
        a[:, -1] = 1
    elif kind == "columns":
        np.fill_diagonal(a, 0)
        np.fill_diagonal(a, np.abs(a).sum(0) * rng.choice([-1, 1], size=n))
    elif kind == "rows":
        np.fill_diagonal(a, 0)
        np.fill_diagonal(a, np.abs(a).sum(1) * rng.choice([-1, 1], size=n))
    else:
        a = a @ a.T
    s, ratio = a.copy(), 0
    d, top = np.abs(np.diag(a)), np.abs(a).max(0)
    for k in range(n):
        if k:
            s = s - np.outer(s[:, k - 1] / s[k - 1, k - 1], s[k - 1])
        scale = {"pivots": (1 + g) ** k * top, "columns": 2 * d, "rows": 2 * d[:, None],
                 "spd": np.sqrt(np.outer(d, d))}[kind] * np.ones((n, n))
        ratio = max(ratio, (np.abs(s) / scale)[k:, k:].max())
    return ratio


for kind, name in (("pivots", "IsLU.norm_activeMatrix_le"),
                   ("columns", "IsLU.norm_activeMatrix_le_of_col_dominant"),
                   ("rows", "IsLU.norm_activeMatrix_le_of_row_dominant"),
                   ("spd", "IsLU.norm_activeMatrix_le_of_posDef")):
    report(name, [elimination(n, kind) for n in list(range(2, 9)) * 6])


def chop(x, t):
    """Rounding to `t` binary digits, without limits on the exponent."""
    m, e = np.frexp(x)
    return np.ldexp(np.round(np.ldexp(m, t)), e - t)


def quotient(c, x, y, d, t):
    for p, q in zip(x, y):
        c = chop(c - chop(p * q, t), t)
    return chop(c / d, t)


def float_lu(a, t):
    """Elimination without exchanges, with `t` digits."""
    n = len(a)
    low, up = np.eye(n), np.zeros((n, n))
    for j in range(n):
        for i in range(n):
            m = min(i, j)
            value = quotient(a[i, j], low[i, :m], up[:m, j], 1 if i <= j else up[j, j], t)
            (up if i <= j else low)[i, j] = value
    return low, up


def substitutions(low, up, b, t):
    n = len(b)
    y, x = np.zeros(n), np.zeros(n)
    for i in range(n):
        y[i] = quotient(b[i], low[i, :i], y[:i], low[i, i], t)
    for i in reversed(range(n)):
        x[i] = quotient(y[i], up[i, :i:-1], x[:i:-1], up[i, i], t)
    return y, x


def half_precision(n):
    """Elimination and substitutions in half precision: `u = 2 ** -11`."""
    u = 2.0**-11
    a, b = chop(rng.uniform(-1, 1, (n, n)) + 2 * np.eye(n), 11), chop(rng.uniform(-1, 1, n), 11)
    low, up = float_lu(a, 11)
    y, x = substitutions(low, up, b, 11)
    g, g3, size = n * u / (1 - n * u), 3 * n * u / (1 - 3 * n * u), np.abs(low) @ np.abs(up)
    return ((np.abs(low @ up - a) / (g * size)).max(),
            (np.abs(b - low @ y) / (g * np.abs(low) @ np.abs(y))).max(),
            (np.abs(b - a @ x) / (g3 * size @ np.abs(x))).max())


table = [half_precision(n) for n in list(range(1, 13)) * 4]
for k, name in enumerate(("IsFloatLU.abs_sub_le", "IsForwardSubstitution.exists_eq",
                          "IsFloatLU.exists_solve")):
    report(name, [r[k] for r in table])


def backward_error(n):
    """Random perturbations, and the smallest one in the Euclidean norm."""
    a, y = rng.normal(size=(n, n)), rng.normal(size=n)
    size, g, eps = rng.uniform(0, 1, (n, n)), rng.uniform(0, 1, n), rng.uniform(0, 1)
    signs = rng.choice([-1, 1], n)
    e, f = eps * size * np.outer(signs, np.sign(y)), -eps * g * signs
    b = (a + e) @ y - f
    r, alpha, beta = b - a @ y, norm(e, 2), norm(f)
    s = alpha * norm(y) + beta
    best = alpha / s * np.outer(r, y) / norm(y)
    return ((np.abs(r) / (eps * (size @ np.abs(y) + g))).max(), norm(r) / s,
            norm(best @ y + beta / s * r - r) + norm(best, 2) / (alpha * norm(r) / s))


table = [backward_error(n) for n in list(range(1, 9)) * 4]
report("exists_perturbation_iff_forall_norm_le", [r[0] for r in table], sharp=True)
report("exists_perturbation_iff_norm_le", [r[1] for r in table])
report("exists_perturbation_iff_norm_le, optimal", [r[2] for r in table], sharp=True)


def multistep(alpha, beta, r, n):
    """A method of order `r` for the rotation `y' = a J y`, with `n` steps and perturbed data."""
    k, a, h = len(alpha) - 1, rng.uniform(0.2, 2), rng.uniform(0.3, 1) / n
    # the best constant of zero-stability: the sum of the basis solutions
    basis = np.vstack([np.eye(k), np.zeros((400, k))])
    for m in range(400):
        basis[m + k] = -alpha[:-1] @ basis[m:m + k]
    s = np.abs(basis).sum(1).max()
    y = lambda t: np.exp(1j * a * t)
    exact = y(h * np.arange(n + k))
    size = h ** (r + 1) * a ** (r + 1) * sum(
        (abs(alpha[i]) * i ** (r + 1) / (r + 1) + abs(beta[i]) * i**r) / math.factorial(r)
        for i in range(k + 1))
    defect = [alpha @ exact[m:m + k + 1] - h * 1j * a * beta @ exact[m:m + k + 1] for m in range(n)]
    e0 = rng.choice([0, 1e-3])
    u = np.array(exact)
    u[:k] += e0 * np.exp(2j * np.pi * rng.uniform(size=k))
    for m in range(n):
        u[m + k] = ((h * 1j * a * beta[:-1] - alpha[:-1]) @ u[m:m + k]) / (1 - h * 1j * a * beta[-1])
    kappa = 1 - h * a * s * abs(beta[-1])
    if kappa <= 0:
        return np.abs(defect).max() / size, 0
    bound = s * (e0 + n * size / kappa) * np.exp(n * h * a * s * np.abs(beta).sum() / kappa)
    return np.abs(defect).max() / size, np.abs(u - exact).max() / bound


methods = [([0, -1, 1], [-1 / 2, 3 / 2, 0], 2), ([1 / 3, -4 / 3, 1], [0, 0, 2 / 3], 2),
           ([0, 0, -1, 1], [5 / 12, -16 / 12, 23 / 12, 0], 3), ([-1, 0, 1], [0, 2, 0], 2),
           ([0, -1, 1], [-1 / 12, 8 / 12, 5 / 12], 3), ([-1, 1], [1 / 2, 1 / 2], 2),
           ([-2 / 11, 9 / 11, -18 / 11, 1], [0, 0, 0, 6 / 11], 3)]
table = [multistep(np.array(al), np.array(be), r, n) for al, be, r in methods for n in (5, 20, 60)]
report("HasMultistepOrder.norm_sub_le", [r[0] for r in table])
report("IsZeroStableWith.convergence", [r[1] for r in table])


def cubic_spline(n, clamped, kind):
    """Spline of a function with the fourth derivative `m[i]` between the nodes `i` and `i + 1`."""
    l = np.ones(n) if kind == "sharp" else rng.uniform(0.3, 1, size=n)
    m = (-1.0) ** np.arange(n) if kind == "sharp" else rng.uniform(-1, 1, size=n)
    # jets of the function at the nodes: value and three derivatives
    jets = np.zeros((n + 1, 4))
    jets[0] = rng.normal(size=4)
    taylor = lambda c, k, r: sum(
        c[j] * r ** (j - k) / math.factorial(j - k) for j in range(k, len(c)))
    for i in range(n):
        jets[i + 1] = [taylor([*jets[i], m[i]], k, l[i]) for k in range(4)]
    # the second derivatives of the spline at the nodes
    a, b = np.eye(n + 1), jets[:, 2].copy()
    slope = np.diff(jets[:, 0]) / l
    for i in range(1, n):
        a[i, i - 1:i + 2] = l[i - 1], 2 * (l[i - 1] + l[i]), l[i]
        b[i] = 6 * (slope[i] - slope[i - 1])
    if clamped:
        a[0, :2], b[0] = [2 * l[0], l[0]], 6 * (slope[0] - jets[0, 1])
        a[n, n - 1:], b[n] = [l[-1], 2 * l[-1]], 6 * (jets[n, 1] - slope[-1])
    mom = np.linalg.solve(a, b)
    h, top, third, energy = l.max(), np.zeros(3), 0, np.zeros(3)
    r, w = np.polynomial.legendre.leggauss(4)
    for i in range(n):
        s = [jets[i, 0], slope[i] - l[i] * (2 * mom[i] + mom[i + 1]) / 6, mom[i],
             (mom[i + 1] - mom[i]) / l[i]]
        err = [*(jets[i] - s), m[i]]
        x = np.linspace(0, l[i], 41)
        top = np.maximum(top, [np.abs(taylor(err, k, x)).max() for k in range(3)])
        third = max(third, np.abs(taylor(err, 3, x)).max() / (l[i] + h**2 / l[i]) * 2)
        q, v = l[i] * (r + 1) / 2, l[i] * w / 2
        f2, s2 = taylor([*jets[i], m[i]], 2, q), taylor(s, 2, q)
        energy += [v @ s2**2, v @ (f2 - s2) ** 2, v @ f2**2]
    size = np.abs(m).max()
    return top / size / [5 / 384 * h**4, h**3 / 24, 3 / 8 * h**2], third / size, energy


sharp = [cubic_spline(44, c, "sharp") for c in (True, False)]
table = [cubic_spline(n, c, "random") for n in (1, 2, 3, 8, 30) for c in (True, False)
         for _ in range(20)]
for k, name in enumerate(["abs_sub_le", "abs_deriv_sub_le", "abs_iteratedDeriv_two_sub_le"]):
    report(f"IsSpline.{name}", [r[0][k] for r in sharp + table], sharp=k < 2)
report("IsSpline.abs_iteratedDeriv_three_sub_le", [r[1] for r in sharp + table])
identity = [(e[0] + e[1]) / e[2] for (_, _, e), c in zip(table, itertools.cycle([1] * 20 + [0] * 20))
            if c]
report("IsSpline.integral_sq_eq", identity + [1 / r for r in identity], sharp=True)


def qr_iteration(x, lam, shifts):
    """Largest ratios for the entries below the diagonal and on it, after the steps with `shifts`."""
    n, y = len(lam), np.linalg.inv(x)
    t = x @ np.diag(lam) @ y
    for mu in shifts:
        q, r = np.linalg.qr(t - mu * np.eye(n))
        s = np.sign(np.diag(r))
        t = (s[:, None] * r) @ (q * s) + mu * np.eye(n)
    delta = np.abs([np.prod(v - shifts) for v in lam])
    kappa = norm(x, 2) * norm(y, 2)
    # the multipliers of each leading block, extended by zero, and the ratio of the polynomials
    blocks = []
    for p in range(n + 1):
        g, ratio = np.zeros((n, n)), 0
        if 0 < p < n:
            g[p:, :p] = y[p:, :p] @ np.linalg.inv(y[:p, :p])
            ratio = delta[p:].max() / delta[:p].min()
        blocks.append((g, ratio))
    low, diag = [], []
    for j in range(n):
        (g0, r0), (g1, r1) = blocks[j], blocks[j + 1]
        if j < n - 1:
            z = norm((lam[:, None] - lam) * g1)
            low.append(np.abs(t[j + 1:, :j + 1]).max() / (kappa * z * r1))
        bound = norm((lam - lam[j])[:, None] * g1) * r1 + norm(g0 * (lam - lam[j])) * r0
        diag.append(abs(t[j, j] - lam[j]) / (kappa * bound))
    return max(low), max(diag)


table = []
for n in (2, 3, 5):
    for _ in range(40):
        lam = np.cumsum(rng.uniform(0.5, 1, size=n))[::-1] * rng.choice([-1, 1], size=n)
        x = np.eye(n) + rng.normal(size=(n, n)) / (2 * n)
        k = rng.integers(0, 8)
        table.append(qr_iteration(x, lam, rng.choice([0, 1]) * rng.uniform(-0.2, 0.2, size=k)))
exact = qr_iteration(np.array([[1, 1], [1, -1]]) / np.sqrt(2), np.array([3.0, 1]), np.zeros(12))
report("IsQRIteration.norm_apply_le", [r[0] for r in table] + [exact[0]], sharp=True)
report("IsQRIteration.norm_diag_sub_le", [r[1] for r in table])


def hermite_error(nodes, mult, jet, top, xs):
    """Error at `xs` of the interpolant with repeated nodes, over `top / N!` times the product."""
    total = sum(mult)
    rows, data = [], []
    for y, m in zip(nodes, mult):
        for j in range(m):
            rows.append([math.perm(k, j) * y ** (k - j) if k >= j else 0 for k in range(total)])
            data.append(jet(y, j))
    p = np.linalg.solve(np.array(rows, float), np.array(data))
    prod = np.prod([(xs - y) ** m for y, m in zip(nodes, mult)], axis=0)
    error = np.abs(jet(xs, 0) - np.polyval(p[::-1], xs))
    return np.max((error / (top / fact(total) * np.abs(prod)))[np.abs(prod) > 1e-3])


def wave(omega, c):
    return lambda y, j: omega ** j * np.sin(omega * y + c + j * np.pi / 2)


def power(n):
    return lambda y, j: math.perm(n, j) * y ** (n - j) if j <= n else 0 * y


waves, powers, xs = [], [], np.linspace(-1, 1, 41)
for _ in range(60):
    nodes = np.linspace(-1, 1, 4)[:rng.integers(1, 5)] + rng.uniform(-0.1, 0.1)
    mult = rng.integers(1, 4, size=len(nodes))
    if sum(mult) <= 8:
        omega = rng.uniform(1, 3)
        waves.append(hermite_error(nodes, mult, wave(omega, rng.uniform(0, 6)), omega ** sum(mult), xs))
        powers.append(hermite_error(nodes, mult, power(sum(mult)), fact(sum(mult)), xs))
report("IsHermiteInterpolant.abs_sub_le", waves + [r - 1e-7 for r in powers])
report("IsHermiteInterpolant.exists_sub_eq", [abs(r - 1) * 1e6 for r in powers])


def rule_error(nodes, product, order, jet, top, weights=None):
    """Error of the interpolatory rule on `[-1, 1]` over `top / order!` times the integral."""
    if weights is None:
        vander = np.vander(nodes, increasing=True).T
        weights = np.linalg.solve(vander, [(1 - (-1) ** (k + 1)) / (k + 1) for k in range(len(nodes))])
    x, w = np.polynomial.legendre.leggauss(400)
    return abs(w @ jet(x, 0) - weights @ jet(nodes, 0)) / (top / fact(order) * (w @ np.abs(product(x))))


symmetric, gauss = [], []
for _ in range(40):
    y = rng.uniform(0.2, 1, size=rng.integers(0, 3))
    nodes = np.concatenate([-y, [0], y])
    n, omega = len(nodes), rng.uniform(1, 3)
    product = lambda t: t * np.prod([t - v for v in nodes], axis=0)
    symmetric.append(rule_error(nodes, product, n + 1, wave(omega, rng.uniform(0, 6)), omega ** (n + 1)))
for nodes in (np.array([0.0]), np.array([-1.0, 0, 1])):
    n = len(nodes)
    product = lambda t: t * np.prod([t - v for v in nodes], axis=0)
    symmetric.append(rule_error(nodes, product, n + 1, power(n + 1), fact(n + 1)))
for n in range(1, 6):
    nodes, weights = np.polynomial.legendre.leggauss(n)
    product = lambda t: np.prod([t - v for v in nodes], axis=0) ** 2
    omega = rng.uniform(1, 3)
    gauss.append(rule_error(nodes, product, 2 * n, wave(omega, 1), omega ** (2 * n), weights))
    gauss.append(rule_error(nodes, product, 2 * n, power(2 * n), fact(2 * n), weights))
report("abs_integral_sub_symmetric_le", symmetric, sharp=True)
report("abs_integral_sub_gauss_le", gauss, sharp=True)


def bspline(t, k, i, x):
    """The recursion of Cox and de Boor: a quotient with zero denominator is zero."""
    if k == 0:
        return ((t[i] <= x) & (x < t[i + 1])).astype(float)
    ratio = lambda a, b: a / b if b else 0 * a
    return (ratio(x - t[i], t[i + k] - t[i]) * bspline(t, k - 1, i, x)
            + ratio(t[i + k + 1] - x, t[i + k + 1] - t[i + 1]) * bspline(t, k - 1, i + 1, x))


def schoenberg(t, k, n, f, x):
    return sum(bspline(t, k, i, x) * f(np.mean(t[i + 1:i + k + 1])) for i in range(n))


marsden, divided, slope, mesh, degree = [], [], [], [], []
for _ in range(60):
    k = rng.integers(2, 6)
    n = k + rng.integers(1, 5)
    t = np.sort(rng.integers(0, 8, size=n + k + 1) + rng.choice([0, 1], size=n + k + 1) * rng.uniform(size=n + k + 1))
    if t[k] == t[n]:
        continue
    x, y, omega, c = np.linspace(t[k], t[n], 31)[:-1], rng.uniform(-2, 10), rng.uniform(0.2, 2), rng.uniform(0, 6)
    total = sum(bspline(t, k, i, x) * np.prod(y - t[i + 1:i + k + 1]) for i in range(n))
    marsden.append(np.max(np.abs(total - (y - x) ** k)) / (1e-9 * 10 ** k))
    f = lambda v: np.sin(omega * v + c)
    error = np.max(np.abs(schoenberg(t, k, n, f, x) - f(x))) / omega ** 2
    mesh.append(error / ((k + 1) / 24 * np.diff(t[1:n + k]).max() ** 2))
    degree.append(error / ((t[n + k - 1] - t[1]) ** 2 / (8 * (k - 1))))
    t = np.cumsum(rng.uniform(0.3, 1, size=k + 2))  # different knots
    x = rng.uniform(t[0], t[-1], size=20)
    weights = [np.prod([t[j] - a for a in t if a != t[j]]) for j in range(k + 2)]
    formula = (t[-1] - t[0]) * sum(np.maximum(t[j] - x, 0) ** k / weights[j] for j in range(k + 2))
    divided.append(np.max(np.abs(bspline(t, k, 0, x) - formula)) / 1e-9)
    formula = k * (bspline(t, k - 1, 0, x) / (t[k] - t[0]) - bspline(t, k - 1, 1, x) / (t[k + 1] - t[1]))
    slope.append(np.max(np.abs((bspline(t, k, 0, x + 1e-6) - bspline(t, k, 0, x)) / 1e-6 - formula)) / 1e-3)
for k in range(2, 7):
    t = np.arange(2 * k + 3.0)
    mesh.append(np.max(schoenberg(t, k, k + 2, np.square, k + 0.3) - (k + 0.3) ** 2) / (2 * (k + 1) / 24))
    bernstein = np.repeat([0.0, 1], k + 1)
    degree.append((schoenberg(bernstein, k, k + 1, np.square, np.array(0.5)) - 0.25) / (2 / (8 * (k - 1))))
report("sum_bspline_mul_prod", marsden)
report("bspline_eq_divDiff", divided)
report("hasDerivWithinAt_bspline", slope)
report("norm_schoenbergOp_sub_le", mesh, sharp=True)
report("norm_schoenbergOp_sub_le_of_mem_Icc", degree)

# --- low and mixed precision --------------------------------------------------------------------
def componentwise(n):
    """The worst perturbations of a system by components, for a small `eps`."""
    a, x, eps = rng.normal(size=(n, n)), rng.normal(size=n), 10 ** rng.uniform(-6, -3)
    size, g, inv = np.abs(rng.normal(size=(n, n))), np.abs(rng.normal(size=n)), np.linalg.inv(a)
    k = np.argmax(np.abs(inv) @ (size @ np.abs(x) + g))
    e, f = -eps * size * np.outer(np.sign(inv[k]), np.sign(x)), eps * g * np.sign(inv[k])
    y = np.linalg.solve(a + e, a @ x + f)
    theta = eps * norm(np.abs(inv) @ size, np.inf)
    return norm(y - x, np.inf) / (eps / (1 - theta) * norm(np.abs(inv) @ (size @ np.abs(x) + g), np.inf))


def refinement(n, tr):
    """Factors with 11 digits, residuals with `tr` digits rounded to 11, updates with 24 digits."""
    uf, us, u, ur = 2.0**-11, 2.0**-11, 2.0**-24, 2.0**-tr
    a, z = chop(rng.uniform(-1, 1, (n, n)) + 2 * np.eye(n), 11), chop(rng.uniform(-1, 1, n), 11)
    b, inv = a @ z, np.abs(np.linalg.inv(a))  # the product is exact
    low, up = float_lu(a, 11)
    theta = 3 * n * uf / (1 - 3 * n * uf) * norm(inv @ np.abs(low) @ np.abs(up), np.inf)
    gamma = (1 + us) * (n + 1) * ur / (1 - (n + 1) * ur)
    phi, cond = theta / (1 - theta), inv @ np.abs(a)
    rho = (1 + u) * (phi + (1 + phi) * (us + gamma) * norm(cond, np.inf))
    if theta >= 1 or rho >= 1:
        return []
    size = lambda v: norm(v, np.inf)
    level = (u * size(z) + (1 + u) * (1 + phi) * 2 * gamma * size(cond @ np.abs(z))) / (1 - rho)
    x, ratios = np.zeros(n), []
    for i in range(1, 7):
        r = np.array([quotient(b[j], a[j], x, 1, tr) for j in range(n)])
        x = chop(x + substitutions(low, up, chop(r, 11), 11)[1], 24)
        ratios.append(size(x - z) / (rho**i * size(z) + level))
    return ratios


def reduced_residual(n):
    """A solver that only reduces the residual by `phi`, with errors of the largest size."""
    a, b, x = rng.normal(size=(n, n)), rng.normal(size=n), np.zeros(n)
    alpha, beta, u, phi = rng.uniform(0, 0.2), rng.uniform(0, 0.1), rng.uniform(0, 0.1), rng.uniform(0, 0.6)
    size = lambda v: norm(v, np.inf)
    unit = lambda: (lambda v: v / size(v))(rng.normal(size=n))
    top, residuals, largest = norm(a, np.inf), [size(b)], 0.0
    for _ in range(8):
        r = b - a @ x
        r = r + (alpha * size(r) + beta * (top * size(x) + size(b))) * unit()
        x = x + np.linalg.solve(a, r + phi * size(r) * unit())
        x = x + u * size(x) * unit()
        residuals.append(size(b - a @ x))
        largest = max(largest, size(x))
    rho = phi + (1 + phi) * alpha
    level = ((1 + phi) * beta * (top * largest + size(b)) + u / (1 - u) * top * largest) / (1 - rho)
    return max(r / (rho**i * size(b) + level) for i, r in enumerate(residuals))


report("norm_sub_le_of_abs_le", [componentwise(n) for n in list(range(1, 9)) * 4])
for digits in (53, 24):
    report(f"refinement_lu_norm_sub_le, {digits}",
           [q for n in list(range(1, 7)) * 4 for q in refinement(n, digits)])
report("refinement_residual_le", [reduced_residual(n) for n in list(range(1, 9)) * 6])


def float_sum(x, t):
    """From left to right with `t` digits: result and exact errors of the additions."""
    s, errors = x[0], []
    for v in x[1:]:
        new = chop(s + v, t)
        errors.append(s + v - new)
        s = new
    return s, errors


def halves(x, t):
    while len(x) > 1:
        x = chop(x[::2] + x[1::2], t)
    return x[0]


def kahan(x, t):
    s = c = 0.0
    for v in x:
        y = chop(v - c, t)
        new = chop(s + y, t)
        s, c = new, chop(chop(new - s, t) - y, t)
    return s, c


def sums(k, sign):
    """`2 ** k` numbers with 11 digits; the sums in double precision are exact."""
    n, u, v = 2**k, 2.0**-11, 2.0**-24
    x = chop(rng.uniform(sign, 1, n), 11)
    exact, size = x.sum(), np.abs(x).sum()
    plain, errors = float_sum(x, 11)
    blocks = np.array([float_sum(row, 11)[0] for row in x.reshape(2 ** (k // 2), -1)])
    b, m = 2 ** (k - k // 2) - 1, len(blocks) - 1
    pair = kahan(x, 11)
    last = chop(plain + float_sum(errors, 11)[0], 11)
    growth = lambda i: (1 + u) ** i - 1
    return (abs(plain - exact) / (growth(n - 1) * size), abs(halves(x, 11) - exact) / (growth(k) * size),
            abs(float_sum(blocks, 24)[0] - exact) / (((1 + v) ** m * (1 + u) ** b - 1) * size),
            abs(pair[0] - pair[1] - exact) / ((2 * u + 10 * n * u * u) * size),
            abs(pair[0] - exact) / (u * abs(exact) + (2 * u + 10 * n * u * u) * size),
            abs(last - exact) / (u * abs(exact) + (1 + u) * growth(n - 2) * growth(n - 1) * size))


table = [sums(k, sign) for k in range(1, 7) for sign in (-1, 0) for _ in range(20)]
for k, name in enumerate(("abs_sequential_sub_le", "abs_pairwise_sub_le", "abs_blocked_sub_le",
                          "abs_kahanSum_sub_le", "abs_kahanSum_fst_sub_le",
                          "abs_compensated_sequential_sub_le")):
    report(name, [r[k] for r in table])


def worst_kahan(n, u):
    """Errors chosen at random among the extreme ones, on one large datum and some small ones."""
    x = np.append(1.0, rng.uniform(-1, 1, n - 1) * rng.choice([0, 1e-3, 1]))
    s = c = 0.0
    for v in x:
        e = u * rng.choice([-1, 1], 4)
        y = (v - c) * (1 + e[0])
        new = (s + y) * (1 + e[1])
        s, c = new, ((new - s) * (1 + e[2]) - y) * (1 + e[3])
    size = np.abs(x).sum()
    bound = (2 * u + 10 * n * u * u) * size
    return abs(s - c - x.sum()) / bound, abs(s - x.sum()) / (u * abs(x.sum()) + bound)


table = [worst_kahan(n, 1e-6) for n in range(2, 7) for _ in range(1000)]
report("abs_kahanSum_sub_le, worst", [r[0] for r in table])
report("abs_kahanSum_fst_sub_le, worst", [r[1] for r in table])


# --- few digits: all the numbers, all the choices for the ties ---------------------------------
def last_unit(x, beta, t):
    unit = Fraction(1)
    while beta**t * unit <= abs(x):
        unit *= beta
    while beta ** (t - 1) * unit > abs(x):
        unit /= beta
    return unit


def nearest(x, beta, t):
    """All the numbers with `t` digits nearest to `x`, a fraction or an integer."""
    if x == 0:
        return [0]
    unit = last_unit(x, beta, t)
    low = x // unit * unit
    below, above = x - low, low + unit - x
    return [low] * (below <= above) + [low + unit] * (above <= below and below > 0)


def two_sum(a, b, fl):
    for s in fl(a + b):
        for a1 in fl(s - b):
            for b1 in fl(s - a1):
                for c, d in itertools.product(fl(a - a1), fl(b - b1)):
                    yield from ((s, e) for e in fl(c + d))


def fast_two_sum(a, b, fl):
    return ((s, e) for s in fl(a + b) for z in fl(s - a) for e in fl(b - z))


def few_digits(beta, t, exponents):
    """Largest error of the two algorithms; products and quotients with a remainder that is not
    exact; rounding error over the two bounds."""
    fl = functools.lru_cache(None)(lambda x: nearest(x, beta, t))
    low = {m * beta**e for m in range(beta**t) for e in range(exponents)}
    numbers = sorted(low | {-x for x in low})
    pairs = [(a, b) for a in low for b in numbers]
    slow = max(abs(s + e - a - b) for a, b in pairs for s, e in two_sum(a, b, fl))
    fast = max(abs(s + e - a - b) for a, b in pairs if abs(b) <= a for s, e in fast_two_sum(a, b, fl))
    exact = lambda x: fl(x) == [x]
    lost = [(a, b) for a, b in pairs if not all(exact(a * b - p) for p in fl(a * b))
            or b and not all(exact(a - q * b) for q in fl(Fraction(a, b)))]
    u = Fraction(1, 2 * beta ** (t - 1))
    errors = [(abs(s - x), x, s) for x in range(1, beta ** (t + 2)) for s in fl(x)]
    return slow, fast, len(lost), max(e / (u / (1 + u) * x) for e, x, _ in errors), \
        max(e / (u * s) for e, _, s in errors)


table = {(beta, t): few_digits(beta, t, e) for beta, t, e in (
    (2, 1, 7), (2, 2, 6), (2, 3, 6), (3, 1, 5), (3, 2, 4), (4, 2, 3), (5, 2, 2), (10, 1, 3))}
report("IsNearest.abs_sub_le", [float(r[3]) for r in table.values()], sharp=True)
report("IsNearest.abs_sub_le_mul_abs", [float(r[4]) for r in table.values()], sharp=True)
report("isFloat_mul_sub, isFloat_sub_mul", [2.0 * r[2] for r in table.values()])
report("twoSum_eq", [2.0 * float(r[0]) for r in table.values()])
report("fastTwoSum_eq", [2.0 * float(r[1]) for (beta, _), r in table.items() if beta <= 3])
report("fastTwoSum_eq, false from base four",
       [2.0 * (r[1] == 0) for (beta, t), r in table.items() if beta > 3 and t > 1])


def compensated(x, t):
    """All the operations with `t` digits."""
    p, r, fl = x[0], 0.0, lambda v: [chop(v, t)]
    for v in x[1:]:
        (p, e), = two_sum(p, v, fl)
        r = chop(r + e, t)
    return chop(p + r, t)


def one_precision(n, sign, t=11):
    u, x = 2.0**-t, chop(rng.uniform(sign, 1, n), t)
    exact, size = x.sum(), np.abs(x).sum()
    return abs(compensated(x, t) - exact) / (
        u * abs(exact) + (1 + u) * ((1 + u) ** (n - 2) - 1) * ((1 + u) ** (n - 1) - 1) * size)


report("abs_compensatedSum_sub_le",
       [one_precision(n, sign) for n in (2, 3, 10, 50, 200) for sign in (-1, 0) for _ in range(10)])

# --- random rounding errors: exact means, no simulation ------------------------------------------
def all_signs(step, start, n, sizes):
    """The values after `n` steps, for all the signs of the errors."""
    values = np.array([start], dtype=float)
    for k in range(n):
        values = np.concatenate([step(k, values, e) for e in itertools.product(
            *((-s, s) for s in sizes))])
    return values


def random_scheme(psi, rho, n, u, y):
    values, exact = all_signs(lambda k, v, e: psi(v) + e[0], y, n, [u]), y
    for _ in range(n):
        exact = psi(exact)
    return ((values - exact) ** 2).mean() / sum(rho ** (2 * k) * u * u for k in range(n))


def signs_dot(n, w, u, s0, q):
    """Mean and variance of a sum of products `q`, with errors `± w` and `± u`."""
    values = all_signs(lambda k, v, e: (v + q[k] * (1 + e[0])) * (1 + e[1]), s0, n, [w, u])
    exact, size = s0 + sum(q[:n]), abs(s0) + np.abs(q[:n]).sum()
    return 1 + abs(values.mean() - exact), ((values - exact) ** 2).mean() / (
        ((1 + w * w) * (1 + u * u) ** n - 1) * size**2)


report("integral_norm_sub_sq_le", [random_scheme(lambda v: r * v, r, n, 0.1, 1.0)
                                   for r in (0.5, 1, 1.2) for n in range(1, 12)], sharp=True)
report("integral_norm_sub_sq_le, nonlinear", [random_scheme(lambda v: r * np.sin(v), r, n, 0.3, y)
                                              for r in (0.5, 1, 1.2) for n in range(1, 12) for y in (0, 1, 2)])
table = [signs_dot(n, *rng.uniform(0, 0.5, 2), rng.uniform(-1, 1), rng.uniform(-1, 1, 6))
         for n in range(1, 7) for _ in range(20)]
report("integral_floatDot, mean", [r[0] for r in table], sharp=True)
report("integral_floatDot, variance", [r[1] for r in table])
report("integral_floatDot, one product", [signs_dot(1, w, u, 0.0, np.ones(1))[1]
                                          for w in (0.1, 0.5) for u in (0.1, 0.5)], sharp=True)


def product_tail(n, u, t):
    """Probability that a product of `n` factors `1 ± u` is far from one, over its bound."""
    bound = math.exp(t * math.sqrt(n) * u + n * u * u / (2 * (1 - u))) - 1
    far = [math.comb(n, k) for k in range(n + 1)
           if abs(math.exp(k * math.log1p(u) + (n - k) * math.log1p(-u)) - 1) > bound]
    return sum(far) / 2**n / (2 * math.exp(-t * t / 2))


def product_bound(n, u):
    d, sign = u * rng.uniform(-1, 1, n), rng.choice([-1, 1], n)
    return abs(np.prod((1 + d) ** sign) - 1) / (
        math.exp(abs(sign @ d) + n * u * u / (2 * (1 - u))) - 1)


report("abs_log_one_add_sub_le", [abs(math.log1p(d * u) - d * u) / (u * u / (2 * (1 - u)))
                                  for u in (1e-3, 0.1, 0.5, 0.99) for d in np.linspace(-1, 1, 41)])
report("abs_prod_zpow_sub_one_le", [product_bound(n, u) for n in (1, 2, 10, 100)
                                    for u in (1e-3, 0.1, 0.9) for _ in range(50)])
report("measure_prod_gt_le", [product_tail(n, u, t) for n in (1, 2, 10, 100, 1000)
                              for u in (2.0**-11, 0.01, 0.1) for t in np.arange(0.5, 5, 0.25)])


def stochastic(x, beta, t):
    """The results of stochastic rounding with their probabilities."""
    if x == 0:
        return [(0, 1)]
    unit = last_unit(x, beta, t)
    low = x // unit * unit
    up = (x - low) / unit
    return [(low, 1 - up), (low + unit, up)]


def stochastic_dot(s0, q, beta, t):
    """The exact law of the sum of the products `q`, each operation with stochastic rounding: error
    of the mean, variance and probability of a large error over their bounds."""
    law = {s0: Fraction(1)}
    for v in q:
        new = {}
        for s, p in law.items():
            for (a, pa), (r, pr) in ((a, b) for a in stochastic(v, beta, t)
                                     for b in stochastic(s + a[0], beta, t)):
                new[r] = new.get(r, 0) + p * pa * pr
        law = new
    u, n = Fraction(1, 2 * beta ** (t - 1)), len(q)
    exact, size = s0 + sum(q), abs(s0) + sum(map(abs, q))
    variance = sum(p * (s - exact) ** 2 for s, p in law.items())
    scale = math.sqrt(n + 1) * 2 * u * (1 + 2 * u) ** n * size
    return 2.0 * (sum(p * s for s, p in law.items()) != exact), \
        float(variance / (((1 + u * u) ** (n + 1) - 1) * size**2)), \
        max(float(sum(p for s, p in law.items() if abs(s - exact) > a * scale)) /
            (2 * math.exp(-a * a / 2)) for a in (0.01, 0.1, 0.5, 1, 2))


def one_rounding(x, beta, t):
    """Mean, variance and largest value of the relative error."""
    u, law = Fraction(1, 2 * beta ** (t - 1)), stochastic(x, beta, t)
    return 2.0 * (sum(p * s for s, p in law) != x), \
        float(sum(p * (s / x - 1) ** 2 for s, p in law) / u**2), \
        max(float(abs(s / x - 1) / (2 * u)) for s, p in law if p)


table = [one_rounding(Fraction(m, 64), beta, t) for m in range(-999, 1000) if m
         for beta, t in ((2, 1), (2, 3), (10, 1), (10, 2))]
report("integral_stochasticError, mean", [r[0] for r in table])
report("integral_stochasticError, variance", [r[1] for r in table])
report("abs_stochasticError_le", [r[2] for r in table])
table = [stochastic_dot(Fraction(int(rng.integers(-99, 99)), 8), [
    Fraction(int(v), 64) for v in rng.integers(-99 * sign, 99, n)], beta, t)
    for beta, t in ((2, 2), (2, 5), (10, 1), (10, 2)) for n in (1, 2, 5, 12) for sign in (0, 1)
    for _ in range(3)]
report("integral_stochasticDot, mean", [r[0] for r in table])
report("integral_stochasticDot, variance", [r[1] for r in table])
report("measure_stochasticDot_gt_le", [r[2] for r in table])

# --- Cholesky in low precision, diagonal scaling, preconditioners ------------------------------
def float_cholesky(a, t):
    """Factor with `t` digits, or None if a pivot is not positive."""
    n = len(a)
    r = np.zeros((n, n))
    for j in range(n):
        for i in range(j):
            r[i, j] = quotient(a[i, j], r[:i, i], r[:i, j], r[i, i], t)
        pivot = quotient(a[j, j], r[:j, j], r[:j, j], 1, t)
        if pivot <= 0:
            return None
        r[j, j] = chop(math.sqrt(pivot), t)
    return r


def scaled(a):
    """Ones on the diagonal, and the smallest eigenvalue."""
    s = a / np.sqrt(np.outer(np.diag(a), np.diag(a)))
    return s, np.linalg.eigvalsh(s)[0]


def spd(n, rank):
    """Positive semidefinite, with a bad scaling."""
    b = rng.normal(size=(rank, n)) * 2.0 ** rng.integers(-9, 9, n)
    return b.T @ b


def cholesky_errors(n):
    """Half precision, `u = 2 ** -11`: factor, columns, solution, error with the norm of the diagonal."""
    u, a = 2.0**-11, chop(spd(n, 3 * n), 11)
    lam, d, z = scaled(a)[1], np.sqrt(np.diag(a)), rng.normal(size=n)
    r, b = float_cholesky(a, 11), a @ z
    x = substitutions(r.T, r, b, 11)[1]
    g, c = (n + 1) * u, (3 * n + 1) * u / (1 - (4 * n + 2) * u)
    theta, size = c * n / lam, np.abs(r.T) @ np.abs(r)
    return ((np.abs(r.T @ r - a) / (g / (1 - g) * size)).max(),
            (np.abs(r.T @ r - a) / (g / (1 - 2 * g) * np.outer(d, d))).max(),
            ((r**2).sum(0) / ((1 - g) / (1 - 2 * g) * d**2)).max(),
            (np.abs(b - a @ x) / (c * d * (d @ np.abs(x)))).max(),
            norm(d * (x - z)) / (theta / (1 - theta) * norm(d * z)) if theta < 1 else 0)


def shifted(n, t):
    """A singular matrix rounded to `t` digits, with the increase of the diagonal: the method must
    reach the end."""
    u, a = 2.0**-t, spd(n, max(1, n // 2))
    mu = 1.001 * n * (n + 1) * u / (1 - 2 * (n + 1) * u)
    c = chop(a, t)
    np.fill_diagonal(c, chop((1 + (n - 1) * u) / (1 - mu) * np.diag(a) * (1 + 2 * u), t))
    return 0 if float_cholesky(c, t) is not None else 2


def worst_breakdown(n, u):
    """The largest `lam` such that `(1 - lam) * ones + lam * identity` has a breakdown, with errors
    of size `u` in the worst direction, over the threshold of the theorem."""
    def breaks(c):
        r = np.zeros((n, n))
        for j in range(n):
            for i in range(j):
                v = c
                for k in range(i):
                    v = (v - r[k, i] * r[k, j] * (1 - u)) * (1 + u)
                r[i, j] = v / r[i, i] * (1 + u)
            v = 1.0
            for k in range(j):
                v = (v - r[k, j] ** 2 * (1 + u)) * (1 - u)
            if v <= 0:
                return True
            r[j, j] = math.sqrt(v) * (1 - u)
        return False
    low, up = 0.0, 1.0
    for _ in range(50):
        mid = (low + up) / 2
        low, up = (low, mid) if breaks(mid) else (mid, up)
    return (1 - up) / (n * (n + 1) * u / (1 - 2 * (n + 1) * u))


def van_der_sluis(n):
    """Condition number with the diagonal, over `N` times the one with a random scaling; the largest
    eigenvalue over `N`, for band matrices."""
    b = np.triu(np.tril(rng.normal(size=(n, n)), 1)) * 2.0 ** rng.integers(-5, 5, n)
    a = b.T @ b
    count = (a != 0).sum(1).max()
    values = np.linalg.eigvalsh(scaled(a)[0])
    best = min(np.linalg.cond(a * np.outer(w, w)) for w in
               [np.diag(a) ** -0.5 * np.exp(s * rng.normal(size=n)) for s in np.linspace(0, 1, 30)])
    return values[-1] / values[0] / (count * best), values[-1] / count


def rounded_form(n, u):
    """One minus the smallest eigenvalue after the rounding, over its bound."""
    a = spd(n, rng.integers(1, n + 1))
    c, lam = a * (1 + u * rng.choice([-1, 1], (n, n))), scaled(a)[1]
    c = np.triu(c, 1) + np.triu(c, 1).T + np.diag(np.diag(a) * rng.uniform(1, 2, n))
    return (1 - scaled(c)[1]) / ((1 - lam + u * (n - 1)) * (np.diag(a) / np.diag(c)).max())


def gmres(a, b, k):
    """The iterate `k` from zero, by least squares on an orthonormal basis of the Krylov space."""
    q = [b / norm(b)]
    for _ in range(k - 1):
        v = a @ q[-1]
        for _ in range(2):
            v = v - np.array(q).T @ (np.array(q) @ v)
        q.append(v / norm(v))
    q = np.array(q).T
    return q @ np.linalg.lstsq(a @ q, b, rcond=None)[0] if k else 0 * b


def preconditioned(n, theta, diagonal=False):
    """`M = A (1 + E)` with `|E| = theta`: condition number, distance from the identity, GMRES."""
    a = np.diag(10.0 ** rng.uniform(-3, 3, n))
    e = np.diag(np.linspace(theta, -theta, n)) if diagonal else rng.normal(size=(n, n))
    e, r = theta * e / norm(e, 2), a @ rng.normal(size=n)
    p = np.linalg.inv(np.eye(n) + e)  # the operator `M ^ (-1) A`
    d, g = np.linalg.solve(a, r), theta / (1 - theta)
    errors = [norm(gmres(p, p @ d, k) - d) / ((1 + theta) / (1 - theta) * g**k * norm(d))
              for k in range(1, min(n, 5))]
    return (np.linalg.cond(p) / ((1 + theta) / (1 - theta)), norm(np.eye(n) - p, 2) / g, max(errors))


table = [cholesky_errors(n) for n in list(range(1, 21)) * 2]
for k, name in enumerate(("abs_sub_le", "abs_sub_le_sqrt", "sum_sq_le", "exists_solve", "diagNorm_sub_le")):
    report(f"IsFloatCholesky.{name}", [r[k] for r in table])
report("floatPivot_pos, worst rounding", [worst_breakdown(n, u) for n in (2, 3, 5, 10, 20)
                                          for u in (1e-6, 1e-4, 1e-3)])
report("floatPivot_pos_of_rounded", [shifted(n, t) for n, t in
                                     [(2, 6), (4, 8), (8, 9), (12, 11), (24, 12), (40, 13)] * 6])
table = [van_der_sluis(n) for n in list(range(2, 12)) * 4]
report("diag_scaling_le", [r[0] for r in table])
report("dotProduct_mulVec_le_card_mul", [r[1] for r in table] + [
    np.linalg.eigvalsh(np.ones((n, n)))[-1] / n for n in range(1, 9)], sharp=True)
report("le_dotProduct_mulVec_of_abs_sub_le", [rounded_form(n, u) for n in (2, 2, 3, 5, 9) * 4
                                              for u in (0.5, 0.1, 1e-3)])
table = [preconditioned(n, theta, diagonal) for n in range(2, 9) for theta in (0.01, 0.1, 0.4, 0.8)
         for diagonal in (False, True)]
report("cond_trans_symm_le_div", [r[0] for r in table], sharp=True)
report("norm_sub_symm_apply_le", [r[1] for r in table], sharp=True)
report("norm_sub_le_of_preconditioner", [r[2] for r in table])

# --- Newton's method with errors ---------------------------------------------------------------
def unit(v):
    return v / norm(v)


class Quadratic:
    """`F(z + v) = A v + B(v, v)` with a symmetric `B`; `lip` bounds the change of the derivative."""
    def __init__(self, n):
        self.n, self.z = n, rng.normal(size=n)
        self.a, b = rng.normal(size=(n, n)) + 2 * np.eye(n), rng.normal(size=(n, n, n)) / n
        self.b = (b + b.transpose(0, 2, 1)) / 2
        self.c, self.lip = norm(np.linalg.inv(self.a), 2), 2 * norm(self.b.reshape(n, n * n), 2)

    def __call__(self, y):
        v = y - self.z
        return self.a @ v + self.b @ v @ v

    def jacobian(self, y):
        return self.a + 2 * self.b @ (y - self.z)

    def near(self, t):
        """A point with `C L |y - z| = t`."""
        return self.z + t / (self.c * self.lip) * unit(rng.normal(size=self.n))


def newton_errors(n, t, theta, mu, psi, u):
    """One step with errors of the largest size, over its bound."""
    f, size = Quadratic(n), lambda: unit(rng.normal(size=n))
    y, e = f.near(t), rng.normal(size=(n, n))
    res = f(y) + (mu * norm(f(y)) + psi) * size()
    d = np.linalg.solve(f.jacobian(y) + theta / f.c * e / norm(e, 2), -res)
    new = y + d + u * norm(y + d) * size()
    rate = (1 + mu) * t / 2 + theta + mu * f.c * norm(f.a, 2)
    bound = ((1 + u) * (rate * norm(y - f.z) + f.c * psi) / (1 - t - theta) + u * norm(f.z))
    residual = (norm(res - f(y)) + norm(res + f.jacobian(y) @ d)
                + norm(f.jacobian(y), 2) * norm(new - y - d) + f.lip / 2 * norm(new - y) ** 2)
    return norm(new - f.z) / bound, norm(f(new)) / residual


def inexact_newton(n, t, eta, steps=6):
    """Relative residuals of size `eta` in the linear equations: one step and all the steps."""
    f = Quadratic(n)
    y, one, many = f.near(t), [], []
    while f.c * f.lip * f.c * norm(f.a @ (y - f.z)) > t:
        y = f.z + (y - f.z) / 2
    first, rate = norm(f.a @ (y - f.z)), (eta + (1 + eta) * t / 2) / (1 - t)
    for k in range(steps):
        eps = f.c * f.lip * norm(y - f.z)
        if eps < 1e-3:  # then the rounding errors of this script are visible
            break
        new = y + np.linalg.solve(f.jacobian(y), -f(y) + eta * norm(f(y)) * unit(rng.normal(size=n)))
        one.append(norm(f.a @ (new - f.z)) / norm(f.a @ (y - f.z))
                   / ((eta + (1 + eta) * eps / 2) / (1 - eps)))
        y = new
        many.append(norm(f.a @ (y - f.z)) / (rate ** (k + 1) * first))
    return max(one, default=0), max(many, default=0)


def newton_low_precision(n, digits, steps=12):
    """Derivative rounded to `digits` binary digits, sums rounded to 24 digits."""
    f, u, v = Quadratic(n), 2.0**-24, 2.0**-digits
    r = 0.05 / (f.c * f.lip)
    y = f.near(0.05)
    theta = f.c * v * max(norm(abs(f.a) + 2 * abs(f.b) @ abs(y - f.z) * 3, 2), 1e-300)
    shift = (1 + u) * (0.05 / 2 + theta) / (1 - 0.05 - theta)
    level = u * norm(f.z) * n**0.5
    if shift >= 1 or shift * r + level > r:
        return 0
    first, ratios = norm(y - f.z), []
    for k in range(1, steps):
        d = np.linalg.solve(chop(f.jacobian(y), digits), -f(y))
        y = chop(y + d, 24)
        ratios.append(norm(y - f.z) / (shift**k * first + level / (1 - shift)))
    return max(ratios)


def quadratic_sequence(k0, beta, e):
    ratios, first = [], e
    for k in range(9):
        ratios.append(e / max((2 * k0 * first) ** 2**k / (2 * k0), 2 * beta))
        e = k0 * e**2 + beta
    return max(ratios)


sizes = [(n, *10.0 ** rng.uniform([-3, -3, -4, -6, -6], [-0.5, -0.5, -0.5, -1, -1]))
         for n in [1, 1, 1, 2, 3, 5] * 40]
table = [newton_errors(*s) for s in sizes]
report("newton_errors_step", [r[0] for r in table])
report("norm_newton_residual_le", [r[1] for r in table])
table = [inexact_newton(n, t, eta) for n in (1, 1, 2, 4) for t in (0.01, 0.1, 0.3)
         for eta in (0, 0.01, 0.1, 0.5) for _ in range(3) if (eta + (1 + eta) * t / 2) / (1 - t) <= 1]
report("inexact_newton_step", [r[0] for r in table])
report("inexact_newton_norm_le", [r[1] for r in table])
report("newton_errors_norm_sub_le", [newton_low_precision(n, t) for n in (1, 2, 4, 8)
                                     for t in (6, 8, 11) for _ in range(4)])
report("quadratic_decay_add", [quadratic_sequence(k, c / (4 * k), e / (2 * k)) for k in (0.1, 1, 7)
                               for c in (1, 0.5, 1e-3, 1e-9) for e in (0, 0.5, 0.9, 1)], sharp=True)

# --- recurrences for the residual, inexact Krylov methods ---------------------------------------
def rounded_cg(n, low, high, steps):
    """Conjugate gradients with products in `low` digits and sums in `high` digits: the residual gap
    over its bounds, in the maximum norm."""
    top, u = (lambda v: abs(v).max()), 2.0**-high
    c, gamma = (1 + u) ** 2, n * 2.0**-low / (1 - n * 2.0**-low)
    a, b = spd(n, n), rng.normal(size=n)
    size, x = abs(a).sum(1).max(), np.zeros(n)
    r = p = b
    xs, ds, total, ratios = [0], [], 0, []
    for k in range(1, steps + 1):
        q = np.zeros(n)
        for j in range(n):  # accumulation by columns
            q = chop(q + chop(chop(a[:, j], 53) * p[j], low), low)
        if p @ q <= 0:
            break
        alpha, old, true = (r @ r) / (p @ q), r @ r, b - a @ x
        ds.append(top(true))
        total += size * (u * top(x) + (c - 1) * top(alpha * p)) + u * top(true)
        total += (c * (1 + gamma) - 1) * size * top(alpha * p)
        x, r = chop(x + chop(alpha * p, high), high), chop(r - chop(alpha * q, high), high)
        xs.append(top(x))
        gap, grow = top(b - a @ x - r), (1 + u) ** k
        step = u * (size * max(xs) + max(ds))
        step += (c * (2 + gamma) - 2) * (2 + u) / (2 - c) * size * max(xs)
        ratios.append((gap / (grow * total), gap / (grow * k * step)))
        p = r + (r @ r) / old * p
    return np.array(ratios).max(0)


def inexact_gmres(n, m, tau):
    """Products with the largest allowed errors: difference of the residuals, coefficients."""
    a, r = np.eye(n) + rng.normal(size=(n, n)) / (3 * n**0.5), rng.normal(size=n)
    v, p, res, f = [unit(r)], [], [norm(r)], []
    for j in range(m):
        f.append(tau / m / res[-1] * 0.3 * unit(rng.normal(size=n)))
        p.append(a @ v[-1] + f[-1])
        y = np.linalg.lstsq(np.array(p).T, r, rcond=None)[0]
        res.append(norm(r - np.array(p).T @ y))
        w = p[-1]
        for _ in range(2):
            w = w - np.array(v).T @ (np.array(v) @ w)
        v.append(unit(w) if norm(w) > 1e-12 else w)
    p, v = np.array(p).T, np.array(v[:m]).T
    sigma = 1 / np.sqrt(np.diag(np.linalg.inv(p.T @ p)))  # distances from the other columns
    bound = sum(res[j] * norm(f[j]) / sigma[j] for j in range(m))
    low = np.linalg.svd(a)[1][-1] - norm(np.array(f))
    return (norm(r - a @ v @ y) - res[-1]) / bound, max(sigma * abs(y) / res[:m]), low / sigma.min()


def flexible_cg(n, theta, steps):
    """Preconditioned residuals with the relative error `theta` in energy at each step."""
    a = spd(n, n)
    energy = lambda v, w: v @ a @ w
    e = rng.normal(size=n)
    first, p, ratios = energy(e, e), None, []
    for k in range(1, steps + 1):
        if energy(e, e) < 1e-18 * first:
            break
        d = rng.normal(size=n)
        z = e + theta * (energy(e, e) / energy(d, d)) ** 0.5 * d
        p = z if p is None else z - energy(z, p) / energy(p, p) * p
        e = e - energy(e, p) / energy(p, p) * p
        ratios.append(energy(e, e) / (theta ** (2 * k) * first))
    return max(ratios)


def inexact_step(n, delta):
    a = spd(n, n)
    e = rng.normal(size=n)
    p = e + rng.uniform(0, 1) * rng.normal(size=n)
    t = e @ a @ p / (p @ a @ p)
    new, best = e - t * (1 + delta) * p, e - t * p
    return new @ a @ new / (best @ a @ best + delta**2 * e @ a @ e)


table = [rounded_cg(n, *digits, 2 * n) for n in (1, 2, 3, 5, 8, 12) for _ in range(4)
         for digits in ((11, 24), (24, 24), (11, 11))]
report("norm_residual_gap_le", [r[0] for r in table])
report("norm_residual_gap_float_le", [r[1] for r in table])
table = [inexact_gmres(n, m, 10.0**-t) for n, m in ((1, 1), (2, 2), (3, 2), (6, 6), (12, 5), (20, 9))
         for t in (1, 2, 4) for _ in range(3)]
report("norm_residual_inexact_gmres_le", [r[0] for r in table], sharp=True)
report("mul_abs_coeff_le", [r[1] for r in table], sharp=True)
report("mul_abs_le_norm_sum_of_orthonormal", [r[2] for r in table])
report("flexible_cg_energy_le", [flexible_cg(n, theta, 5) for n in (2, 3, 5, 10)
                                 for theta in (0.01, 0.1, 0.5, 0.9) for _ in range(3)])
report("energy_inexact_step_le", [inexact_step(n, d) for n in (1, 2, 5) for d in (0.01, 0.1, 0.5, -0.3)
                                  for _ in range(5)], sharp=True)

sys.exit(failed)
