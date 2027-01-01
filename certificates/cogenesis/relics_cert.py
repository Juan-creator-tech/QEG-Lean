"""Interval certificate of the step «Annihilation, scattering and relics» of
Paper V Supp. Prop. S2.10 (v76).  Ball arithmetic: python-flint (Arb).
Run:  python relics_cert.py      (a few seconds; writes relics_result.json beside it)

Inputs (same as cogenesis_cert.py): E_* = 22.16(5) m_n, alpha, hbar_bulk/hbar_ch =
ln(1+sqrt5)(1-7alpha^2), block V_b = (2 l)^3 with l = hbar_bulk/E_*, M_P, kappa_g^2 of main
Sec. (2.476e-34, enclosed in [2.47, 2.48]e-34), PDG lepton and quark masses for g_*(T).
Units GeV, hbar = c = k_B = 1; (hbar c)^2 and c are exact SI constants.

Block form factor <F^2>(p): direction average of prod_i sinc^2(p n_i l), enclosed by
lower/upper Riemann sums on interval cells of the octant (octahedral symmetry).
g_*(T): sum over species of (45/(4 pi^4)) x^3 sum_k (+-1)^(k+1) K_3(k x)/k per dof, x = m/T,
tail after N terms bounded by 8/(3N^3x^3) (K_3(z) <= 8/z^3).
Freeze-out: x_f = ln(0.038 g M_P E_* <sv>/(g_*^{1/2} x_f^{1/2})) with g = 8, iterated on
intervals with g_*(E_*/x) monotone in x; Omega h^2 = 1.07e9 x_f/(g_*^{1/2} M_P <sv>);
fraction of Omega_c h^2 = 0.120 (Planck, contrast value only).
"""
import json, os
from flint import arb, ctx

ctx.prec = 64
HERE = os.path.dirname(os.path.abspath(__file__))
pi = arb.pi()
mn = arb('0.93956299')
Es = arb('22.16', 0.005) * mn
alpha = 1 / arb('137.035999177')
hb = (1 + arb(5).sqrt()).log() * (1 - 7 * alpha ** 2)
ell = hb / Es
Vb = (2 * ell) ** 3
MP = arb('1.22089e19')
hbarc = arb('0.1973269804e-13')          # GeV cm (exact)
cl = arb('2.99792458e10')                # cm/s (exact)
conv_sv = hbarc ** 2 * cl                # GeV^-2 -> cm^3/s
conv_sig = hbarc ** 2                    # GeV^-2 -> cm^2
hbar_s = arb('6.582119569e-25')          # GeV s (exact)
year = arb('3.15576e7')                  # Julian year, s
kg2 = arb('2.475e-34', '0.005e-34')
ND = 1 / (4 * pi)
U = lambda a, b: a.union(b)


def F2(p, n=800):
    """Enclosure of <prod sinc^2(p n_i l)> over the sphere."""
    a = p * ell
    lo = arb(0); hi = arb(0)
    h1 = pi / 2 / n
    for i in range(n):
        th = U(i * h1, (i + 1) * h1)
        st, ct = th.sin(), th.cos()
        wcell = ((i * h1).cos() - ((i + 1) * h1).cos())   # exact weight of the band: int sin dtheta
        for j in range(n):
            ph = U(j * h1, (j + 1) * h1)
            f = ((a * st * ph.cos()).sinc() * (a * st * ph.sin()).sinc() * (a * ct).sinc()) ** 2
            lo += arb(f.lower()) * wcell * h1
            hi += arb(f.upper()) * wcell * h1
    tot = pi / 2   # octant area = int_0^{pi/2} sin = 1, times pi/2
    return U(lo / tot, hi / tot)


def gdof(x, fermion, N=40):
    """Entropy degrees of freedom of one state, normalized to a massless boson."""
    s = arb(0)
    for k in range(1, N + 1):
        s += (-1) ** (k + 1 if fermion else 0) * (k * x).bessel_k(arb(3)) / k
    tail = 8 / (3 * N ** 3 * x ** 3)      # K_3(z) <= 8/z^3, sum_{k>N} k^-4 <= 1/(3N^3)
    s = s + tail * arb(0, 1)
    return 45 / (4 * pi ** 4) * x ** 3 * s


QU = {'u': '0.00216', 'd': '0.00467', 's': '0.0934', 'c': '1.27', 'b': '4.18', 't': '172.7'}
LE = {'e': '0.000511', 'mu': '0.10566', 'tau': '1.77686'}


def gstar(T):
    g = arb(18) + 6 * arb(7) / 8          # photon + gluons, three neutrinos (2 states each)
    for m in QU.values(): g += 12 * gdof(arb(m) / T, True)
    for m in LE.values(): g += 4 * gdof(arb(m) / T, True)
    return g


def sv(w, ff, ident):
    return w * w * Es ** 4 * Vb ** 2 * ff / (2 * pi) * (arb('0.5') if ident else 1)


def freeze(stot, x=U(arb(30), arb(45))):
    for _ in range(12):
        gs = U(gstar(Es / arb(x.upper())), gstar(Es / arb(x.lower())))   # g_* increases with T
        xn = (arb('0.038') * 8 / gs.sqrt() * MP * Es * stot / x.sqrt()).log()
        x = xn
    gs = U(gstar(Es / arb(x.upper())), gstar(Es / arb(x.lower())))
    return x, gs


def s(v, d=3):
    return v.str(d, radius=False) + '  [' + arb(v.lower()).str(4, radius=False) + ', ' + arb(v.upper()).str(4, radius=False) + ']'


out = {}
Fm = F2(Es)                         # massless final quanta, p = E_*
out['<F^2>(p=E*)'] = s(Fm, 4)
out['<F^2>(p transfer = sqrt(E*^2-m_n^2))'] = s(F2((Es * Es - mn * mn).sqrt()), 4)
g2 = 4 * pi * alpha
res = {}
for lab, ff in (('point', arb(1)), ('block', Fm * Fm)):
    sgg, sTT, sdd = sv(g2, ff, True), sv(kg2, ff, True), sv(arb(1), ff, False)
    x, gs = freeze(sgg + sdd)
    Oh2 = arb('1.07e9') * x / (gs.sqrt() * MP * (sgg + sdd))
    x10, gs10 = freeze(sgg + sdd / 10)
    Oh10 = arb('1.07e9') * x10 / (gs10.sqrt() * MP * (sgg + sdd / 10))
    res[lab] = {'sv_gg cm3/s': s(sgg * conv_sv), 'sv_TT cm3/s': s(sTT * conv_sv),
                'sv_conversion cm3/s': s(sdd * conv_sv), 'x_f': s(x), 'g_*(T_f)': s(gs),
                'Omega h2 / 0.120': s(Oh2 / arb('0.120')), 'x8 identical only': s(8 * Oh2 / arb('0.120')),
                'conversion /10: Omega h2 / 0.120': s(Oh10 / arb('0.120'))}
    assert sTT * conv_sv < arb('1e-85')
    assert Oh10 / arb('0.120') < arb('1e-4')
out['rates'] = res
# decays and expansion rate at T = E_*
Gam = g2 ** 2 * Es / (16 * pi)
gsE = gstar(Es)
Hub = arb('1.66') * gsE.sqrt() * Es ** 2 / MP
out['Gamma_2gamma GeV'] = s(Gam); out['g_*(E*)'] = s(gsE); out['H(T=E*) GeV'] = s(Hub)
out['log10 Gamma/H'] = s((Gam / Hub).log() / arb(10).log())
out['log10 Gamma_3gamma/H (factor g^2/(4pi)^2)'] = s((Gam * g2 / (4 * pi) ** 2 / Hub).log() / arb(10).log())
assert Gam / Hub > arb('1e10')
# double-record nuclear move
nnuc = arb('0.16') * (hbarc * arb('1e13')) ** 3       # fm^-3 -> GeV^3
Q = arb('0.002')
ov = (Vb * nnuc) ** 2
rate = (8 * pi * alpha ** 3) ** 4 * Q * ov * (Q / Es) ** 4
out['(V_b n_nuc)^2'] = s(ov); out['T_1/2 yr'] = s(arb(2).log() * hbar_s / rate / year)
# elastic cross sections
mN = arb('0.9389'); mu = Es * mN / (Es + mN)
sig = lambda w, m: (w * Es * Vb) ** 2 * m ** 2 / pi * conv_sig
out['sigma_XN record cm2'] = s(sig(8 * pi * alpha ** 3 * ND * 21 * alpha ** 2, mu))
out['sigma_XN no record cm2'] = s(sig(ND * 21 * alpha ** 2, mu))
out['sigma_XX cm2'] = s(sig(arb(1), Es / 2))
# dark radiation if entropy were conserved
Sd, gsD = arb(10), arb('85.5')
out['Delta N_eff'] = s(arb(4) / 7 * 2 * ((Sd / gsD) * (arb('10.75') / 2)) ** (arb(4) / 3))
json.dump(out, open(os.path.join(HERE, 'relics_result.json'), 'w'), indent=1)
print(json.dumps(out, indent=1))
