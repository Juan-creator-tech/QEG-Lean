"""Interval certificate of the cogenesis equilibrium and of the transfer kinetics
(Paper V v72, Prop 12.14, Prop 12.7 (ii), Supp. Prop. on the cogenesis equilibrium).

(v76, 2/1/2027: the block form factor <F^2> at the transfer momentum is the certified enclosure
[0.6224, 0.6253] of relics_cert.py, no longer the point value 0.624.)
Ball arithmetic: python-flint (Arb).  Run:  python cogenesis_cert.py
Stages save JSON beside this file and are skipped when their file exists, so an
interrupted run continues where it stopped.

chi_-(x) (bosons), chi_+(x) (fermions):
    chi(x) = pi^-2 int_0^inf u^2 e^E/(e^E -/+ 1)^2 du,  E = sqrt(u^2+x^2)
           = pi^-2 x^2 sum_k (+-1)^(k+1) K_2(k x),     tail <= K_2((N+1)x)/(1-e^-x)
For x < 0.3 the integral is evaluated directly with rigorous quadrature.
chi decreases with x, so on a cell [xa, xb] its range is [chi(xb), chi(xa)].
"""
import json, os, time, bisect
from flint import arb, acb, ctx

ctx.prec = 64
HERE = os.path.dirname(os.path.abspath(__file__))
P = lambda name: os.path.join(HERE, name)

# ---- inputs: masses of Paper IV (GeV), E_* = 22.16 m_n c^2 (Paper V Thm 12.4) ----
me = arb('0.510998781e-3')
M = {'u': arb('2.0783e-3'), 'd': arb('4.7235e-3'), 's': arb('93.956e-3'), 'c': arb('1.10338'),
     'b': arb('5.0496'), 't': arb('302.41'), 'e': me, 'mu': me * arb('206.768282386'),
     'tau': me * arb('3477.315335'), 'W': arb('80.3598')}
mn = arb('0.93956299')
Es = arb('22.16', 0.005) * mn
alpha = 1 / arb('137.035999177')
Spk = (1 + arb(5).sqrt()).log()
hb = Spk * (1 - 7 * alpha ** 2)          # hbar_bulk / hbar_ch (Paper V Section 1)
MP = arb('1.22089e19'); gs = arb('85.6'); pi = arb.pi()
xs_ = arb(2) / 5                          # L/(B+q) = -2/5
tgt = 3 / (4 * pi)                        # 3 N_Delta
U = lambda a, b: a.union(b)


def chi_int(x, boson, Ucut=60):
    def f(u, analytic):
        E = (u * u + x * x).sqrt(analytic=analytic)
        s = (E / 2).sinh() if boson else (E / 2).cosh()
        return u * u / (4 * s * s)
    I = acb.integral(f, 0, Ucut)
    tail = arb(0).union(arb(-Ucut).exp() * (Ucut * Ucut + 2 * Ucut + 2) / (1 - arb(-Ucut).exp()) ** 2)
    return (I.real + tail) / pi ** 2


def chi_series(x, boson, N):
    S = arb(0)
    for k in range(1, N + 1):
        t = (k * x).bessel_k(2)
        S += t if (boson or k % 2 == 1) else -t
    tail = ((N + 1) * x).bessel_k(2) / (1 - (-x).exp())
    S += arb(0).union(tail) if boson else arb(0, tail.upper())
    return x * x * S / pi ** 2


def chi(y, boson):
    yf = float(y.mid())
    if yf < 0.3:
        return chi_int(y, boson)
    return chi_series(y, boson, max(8, int(40 / yf) + 1))


FK = ('X1', 'X2', 'b', 't', 'W')


def fast_node(x):
    v = {'X1': chi(x, True), 'X2': chi(x * arb(2).sqrt(), True)}
    for k in ('b', 't', 'W'):
        v[k] = chi(M[k] * x / Es, k == 'W')
    return v


def dump(rows): return [{k: v.str(20, radius=True) for k, v in r.items()} for r in rows]
def load(rows): return [{k: arb(v) for k, v in r.items()} for r in rows]


def stage(name, fn):
    if os.path.exists(P(name)):
        return json.load(open(P(name)))
    out = fn(); json.dump(out, open(P(name), 'w')); return out


# ---- stage 1: nodes ----
xf = [0.16] + [round(0.5 + k / 100, 6) for k in range(2451)]
xr = [round(2.5 + k * 0.002, 6) for k in range(2161)]      # 2.5 .. 6.82
xc = [0.16] + [round(0.5 + k / 10, 6) for k in range(246)]
H = load(stage('nodes_heavy.json', lambda: {'res': dump([fast_node(arb(str(x))) for x in xf])})['res'])
Hr = load(stage('nodes_fine_2p5_9.json', lambda: dump([fast_node(arb(str(x))) for x in xr])))[:len(xr)]
cj = stage('nodes_coarse.json', lambda: {
    'cres': dump([{k: chi(M[k] * arb(str(x)) / Es, False) for k in ('s', 'mu', 'c', 'tau')} for x in xc]),
    'lightlo': {k: chi_int(M[k] * arb(25) / arb(Es.lower()), False).str(20, radius=True) for k in ('u', 'd', 'e')}})
C = load(cj['cres']); LL = {k: arb(v) for k, v in cj['lightlo'].items()}


def coarse_range(xa, xb):
    j = bisect.bisect_right(xc, xa + 1e-12) - 1; k = bisect.bisect_left(xc, xb - 1e-12)
    out = {}
    for s in C[j]:
        v = C[j][s]
        for m in range(j + 1, k + 1): v = U(v, C[m][s])
        out[s] = v
    return out


def cell(ha, hb_, xa, xb):
    h = {s: U(ha[s], hb_[s]) for s in FK}; c = coarse_range(xa, xb)
    light = {k: U(LL[k], arb(1) / 6) for k in LL}
    kX = 3 * h['X1'] + 3 * h['X2']
    Q = {'u': arb(2) / 3, 'd': -arb(1) / 3, 's': -arb(1) / 3, 'c': arb(2) / 3, 'b': -arb(1) / 3, 't': arb(2) / 3}
    ch = {'u': light['u'], 'd': light['d'], 's': c['s'], 'c': c['c'], 'b': h['b'], 't': h['t']}
    cq = {k: 6 * ch[k] for k in Q}; cl = 2 * (light['e'] + c['mu'] + c['tau']); cW = 3 * h['W']
    B0 = sum((cq[k] / 9 for k in Q), arb(0)); BQ = sum((cq[k] * Q[k] / 3 for k in Q), arb(0))
    CQ = sum((cq[k] * Q[k] ** 2 for k in Q), arb(0)) + cl + cW; CL = -cl; LQ = -cl; LLc = cl + arb(1) / 2
    return kX, B0, BQ, CQ, CL, LQ, LLc


def R_of(cf):
    kX, B0, BQ, CQ, CL, LQ, LLc = cf
    a, b, c_, d = CQ, CL, LQ + xs_ * BQ, LLc; e, f = -BQ, -xs_ * (B0 + kX)
    det = a * d - b * c_; muQ = (e * d - b * f) / det
    return kX / (B0 + BQ * muQ)


def kin_of(cf):
    kX, B0, BQ, CQ, CL, LQ, LLc = cf
    det = CQ * LLc - CL * LQ
    B_of = lambda muB, L: B0 * muB + BQ * ((-BQ * muB * LLc - CL * L) / det)
    return kX, B_of(1, 0), B_of(0, 1)


# ---- stage 2: equilibrium ----
def equilibrium():
    out = {'table': {}}
    for x in (0.16, 1.0, 2.0, 3.0, 3.5, 4.0):
        i = xf.index(x); R = R_of(cell(H[i], H[i], x, x))
        out['table'][str(x)] = [R.str(6), (-xs_ * (1 + R)).str(6)]
    cls = [(cell(H[i], H[i + 1], xf[i], xf[i + 1]), xf[i], xf[i + 1]) for i in range(len(xf) - 1)]
    above = [(a, b) for cf, a, b in cls if R_of(cf) > tgt]
    below = [(a, b) for cf, a, b in cls if R_of(cf) < tgt]
    amb = [(a, b) for cf, a, b in cls if not (R_of(cf) > tgt or R_of(cf) < tgt)]
    out['ambiguous_cells'] = amb
    out['above_before_below_after'] = max(b for a, b in above) <= min(a for a, b in amb) and min(a for a, b in below) >= max(b for a, b in amb)
    i = xf.index(3.85); h = {s: U(H[i][s], H[i + 1][s]) for s in FK}
    out['fraction_sigma2'] = (3 * h['X2'] / (3 * h['X1'] + 3 * h['X2'])).str(6)
    out['TD_GeV'] = [str((Es / arb(3.86)).lower()), str((Es / arb(3.85)).upper())]
    return out


# ---- stage 3: transfer kinetics ----
XEND = 6.82
cells = []
for i in range(1, len(xf) - 1):
    xa, xb = xf[i], xf[i + 1]
    if xa >= 2.5 - 1e-9 and xb <= XEND + 1e-9: continue
    cells.append((xa, xb, kin_of(cell(H[i], H[i + 1], xa, xb))))
for j in range(len(xr) - 1):
    if xr[j + 1] <= XEND + 1e-9: cells.append((xr[j], xr[j + 1], kin_of(cell(Hr[j], Hr[j + 1], xr[j], xr[j + 1]))))
cells.sort(key=lambda c: c[0])
assert all(abs(a[1] - b[0]) < 1e-9 for a, b in zip(cells, cells[1:]))
p_ = (Es * Es - mn * mn).sqrt()


def frozen(wfac, F2, nsub=2):
    """Enclosure of R = D/(1-D) at x = 25, from equilibrium at x = 0.5."""
    w = arb(wfac) * alpha ** 3 / (2 * pi); Vb = 8 * (hb / Es) ** 3
    sv = w * w * Es ** 3 * Vb * Vb * p_ / (4 * pi) * F2 ** 2
    kX, kB, ka = cells[0][2]; G = ((1 + ka * xs_) / kB) / (1 / kX + 1 / kB)
    Dl, Du = arb(G.lower()), arb(G.upper())
    for xa, xb, (kX, kB, ka) in cells:
        inv = 1 / kX + 1 / kB; G = ((1 + ka * xs_) / kB) / inv; Gm, Gp = arb(G.lower()), arb(G.upper())
        xa_, xb_ = arb(str(xa)), arb(str(xb)); h = (xb_ - xa_) / nsub
        for s in range(nsub):
            xx = (xa_ + s * h).union(xa_ + (s + 1) * h); T = Es / xx
            A = 12 * (Es * T / (2 * pi)) ** 3 * (-2 * xx).exp() * sv / (xx * arb('1.66') * gs.sqrt() * T * T / MP * T ** 3) * inv
            eS, eL = (-arb(A.upper()) * h).exp(), (-arb(A.lower()) * h).exp()
            du = Du - Gp
            Du = arb((Gp + du * (eL if du >= 0 else eS)).upper()) if (du >= 0 or du <= 0) else arb((Gp + du.union(arb(0))).upper())
            dl = Dl - Gm
            Dl = arb((Gm + dl * (eL if dl <= 0 else eS)).lower()) if (dl >= 0 or dl <= 0) else arb((Gm + dl.union(arb(0))).lower())
    return Dl / (1 - Dl), Du / (1 - Du)


def kinetics():
    out = {'frozen': {}, 'brackets': {}}
    for nm, F2 in (('point', arb(1)), ('block', arb('0.6224').union(arb('0.6253')))):
        for wf in (1.0, float(((arb(5) / 6).root(4)).mid())):
            a, b = frozen(wf, F2); out['frozen'][f'{nm} w={wf:.4f}'] = [a.str(6), b.str(6)]
    for nm, F2, ws in (('point', arb(1), (0.69, 0.71)), ('block', arb('0.6224').union(arb('0.6253')), (1.10, 1.14))):
        out['brackets'][nm] = [(wf, bool(frozen(wf, F2)[0] > tgt), bool(frozen(wf, F2)[1] < tgt)) for wf in ws]
    return out


if __name__ == '__main__':
    t = time.time()
    print(json.dumps(stage('equilibrium_result.json', equilibrium), indent=1))
    print(json.dumps(stage('kinetics_result.json', kinetics), indent=1))
    print('seconds', round(time.time() - t, 1))
