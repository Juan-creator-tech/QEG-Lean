module

public import Mathlib
public import QEG.PaperIV.Series
public import QEG.PaperIV.MarkedReading
public import QEG.PaperIV.ShadowRange
public import QEG.PaperIV.Numerics

/-!
# Paper IV: further hypotheses replaced by derivations

* Node impedance ((C2) of Prop. `prop:chargedfactors`): `FZinv_hasDerivAt` derives the first-order
  term `-1/5` of the reciprocal core amplitude `F_Z^{-1} = r^{-1/2}`; `node_impedance_P2` obtains
  `z_Σ = α/5` from the reading rule (P2) (first-order terms are functions of the shared
  source–determination data) instead of assuming the derivative value.
* Closed return in the muon bracket: `muon_ratio_closed` instantiates `muon_ratio_series` with the
  closed-return factor `1 + α²/(1+3α)` of `muon_from_factors`.
* Photon endpoint and shadow range: `photon_endpoint_root`, `shadow_range_roots` supply the roots
  that `photon_endpoint` and `shadow_range` take as hypotheses (`photon_outer_root`).
-/

@[expose] public section

open Real

namespace QEG.PaperIV.Hypotheses

/-- **First-order term of the reciprocal core amplitude** (Paper III, Thm. 8.21, as certified in
`FZinv_series`): `F_Z^{-1}(α) = r(α)^{-1/2}` has derivative `-1/5` at `α = 0`. -/
theorem FZinv_hasDerivAt :
    HasDerivAt (fun a : ℝ => √((QEG.PaperIV.coreR a)⁻¹)) (-(1 / 5)) 0 := by
  have hN : HasDerivAt (fun a : ℝ => (1 + 5 * a) * (5 + 12 * a)) 37 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_mul 5 |>.const_add 1).mul
      ((hasDerivAt_id (0:ℝ)).const_mul 12 |>.const_add 5)
    convert this using 1
    · funext a; simp
    · simp; norm_num
  have hD : HasDerivAt (fun a : ℝ => 5 * (1 + 3 * a) * (1 + 4 * a)) 35 0 := by
    have := (((hasDerivAt_id (0:ℝ)).const_mul 3 |>.const_add 1).const_mul 5).mul
      ((hasDerivAt_id (0:ℝ)).const_mul 4 |>.const_add 1)
    convert this using 1
    · funext a; simp [mul_assoc]
    · simp; norm_num
  have hR : HasDerivAt QEG.PaperIV.coreR (2 / 5) 0 := by
    have := hN.div hD (by norm_num)
    convert this using 1
    · funext a; simp [QEG.PaperIV.coreR]
    · norm_num
  have hR0 : QEG.PaperIV.coreR 0 = 1 := by simp [QEG.PaperIV.coreR]
  have hI := hR.inv (by rw [hR0]; norm_num)
  have hS := hI.sqrt (by simp [hR0])
  convert hS using 1
  simp [hR0]; norm_num

/-- **Node impedance from the reading rule (P2)** ((C2) of Prop. `prop:chargedfactors`): if the
first-order term of every amplitude is a function of its data (source–determination pair and gate:
no intertwiner separates configurations with the same data), and the radial node, with one-way
amplitude `f(kα)^{1/2}`, shares its data with the radial cochain channel, whose reciprocal amplitude
is `F_Z^{-1} = r^{-1/2}`, then `k = 1/5`, i.e. `z_Σ = α/5`. The value `-1/5` is derived from the
core characters, not assumed. -/
theorem node_impedance_P2 {C D : Type*} (amp : C → ℝ → ℝ) (data : C → D)
    (hP2 : ∃ g : D → ℝ, ∀ c, HasDerivAt (amp c) (g (data c)) 0) (node chan : C) (k : ℝ)
    (hnode : amp node = fun α => √(QEG.PaperIV.MarkedReading.cayley (k * α)))
    (hchan : amp chan = fun α => √((QEG.PaperIV.coreR α)⁻¹)) (hshare : data node = data chan) :
    k = 1 / 5 := by
  obtain ⟨g, hg⟩ := hP2
  have hc : g (data chan) = -(1 / 5) := by
    have := hg chan; rw [hchan] at this; exact this.unique FZinv_hasDerivAt
  have hn := hg node
  rw [hnode, hshare, hc] at hn
  exact QEG.PaperIV.MarkedReading.node_impedance hn

end QEG.PaperIV.Hypotheses

namespace QEG.PaperIV.Hypotheses

open Filter Topology Asymptotics

/-- **The muon bracket with its own closed return**: instantiating `muon_ratio_series` with the
closed-return factor `1 + α²/(1+3α)` of `muon_from_factors` (remainder `-3α³/(1+3α) = O(α³)`). -/
theorem muon_ratio_closed :
    (fun a : ℝ => exp (1 * a) * √((1 - a / 5) / (1 + a / 5)) * (1 + a ^ 2 / (1 + 3 * a))
      - (1 + 4 / 5 * a + 33 / 25 * a ^ 2)) =O[𝓝 0] fun a => a ^ 3 := by
  have hε : (fun a : ℝ => a ^ 2 / (1 + 3 * a) - a ^ 2) =O[𝓝 0] fun a => a ^ 3 := by
    refine QEG.PaperIV.bigO_cube_of_eq (c := fun a => -3 / (1 + 3 * a))
      (by fun_prop (disch := norm_num)) ?_
    filter_upwards [QEG.PaperIV.ev_ne (f := fun a : ℝ => 1 + 3 * a) (by fun_prop) (by norm_num)]
      with a ha
    show a ^ 2 / (1 + 3 * a) - a ^ 2 = a ^ 3 * (-3 / (1 + 3 * a))
    rw [div_sub' ha, mul_div_assoc']
    congr 1; ring
  have := QEG.PaperIV.muon_ratio_series hε
  refine this.congr_left fun a => ?_
  ring_nf

end QEG.PaperIV.Hypotheses

namespace QEG.PaperIV

/-- **The photon endpoint with its root**: the outer photon sphere at `u = 4/27` exists and is
unique (`photon_outer_root`), and it satisfies the certified bounds of `photon_endpoint`. -/
theorem photon_endpoint_root :
    ∃! x : ℝ, 25 / 24 < x ∧ 2 * (x ^ 3 + 4 / 27) ^ 2 = 3 * x ^ 5 ∧ x ≤ 3 / 2 ∧
      (1.32618024901 < x ∧ x < 1.32618024902) := by
  obtain ⟨x, hx, hu⟩ := photon_outer_root (u := 4 / 27) (by norm_num) le_rfl
  refine ⟨x, ⟨hx.1, hx.2.1, hx.2.2, (photon_endpoint hx).1⟩, fun y hy => hu y ⟨hy.1, hy.2.1, hy.2.2.1⟩⟩

/-- **The shadow range with its roots**: for every `0 < u ≤ 4/27` the outer photon spheres at `u`
and at `4/27` exist, and the shadow changes satisfy `Δ(4/27) ≤ Δ(u) < 0`. -/
theorem shadow_range_roots {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 4 / 27) :
    ∃ x x₄ : ℝ, (25 / 24 < x ∧ 2 * (x ^ 3 + u) ^ 2 = 3 * x ^ 5 ∧ x ≤ 3 / 2) ∧
      (25 / 24 < x₄ ∧ 2 * (x₄ ^ 3 + 4 / 27) ^ 2 = 3 * x₄ ^ 5 ∧ x₄ ≤ 3 / 2) ∧
      x₄ / √(1 - x₄ ^ 2 / (x₄ ^ 3 + 4 / 27)) / (3 * √3 / 2) - 1 ≤
        x / √(1 - x ^ 2 / (x ^ 3 + u)) / (3 * √3 / 2) - 1 ∧
      x / √(1 - x ^ 2 / (x ^ 3 + u)) / (3 * √3 / 2) - 1 < 0 := by
  obtain ⟨x, hx, -⟩ := photon_outer_root hu0.le hu1
  obtain ⟨x₄, hx₄, -⟩ := photon_outer_root (u := 4 / 27) (by norm_num) le_rfl
  exact ⟨x, x₄, hx, hx₄, shadow_range hu0 hu1 hx hx₄⟩

end QEG.PaperIV
