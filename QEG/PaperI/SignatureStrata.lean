module

public import QEG.PaperI.LeafSpace
public import QEG.PaperI.InertiaTheorem
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Paper I, Theorem «Bilinear reconstruction of the carrier on its physical quotient» (l. 1472-1507)

* `quad`, `quad_radical`: the quadratic form of a symmetric field and its radical.
* `sigPos_lower`, `sigNeg_lower`: the positive and negative inertia indices cannot drop near a point (a definite subspace stays definite).
* `signature_constant_rank`: on a connected stratum of constant rank, degenerate or not, all the forms have one signature, and they are related by changes of chart. No citation: this
  replaces `signature_constant`, which cited `InertiaOpen` and needed nondegeneracy.
* `Cited.ConstantRankKernel`: the kernel of a smooth field of constant rank is a smooth subbundle (the constant-rank theorem, cited as in the text).
* `nondegenerate_stratum`, and `LeafSpace.physical_quotient` for the degenerate strata that satisfy the hypothesis of the lemma: (ii).
-/

@[expose] public section

namespace QEG.PaperI.LeafSpace

open Topology Set QuadraticMap

variable {n : ℕ}

/-- the quadratic form `v ↦ B(v, v)` -/
noncomputable def quad (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) : QuadraticForm ℝ (Fin n → ℝ) :=
  LinearMap.BilinMap.toQuadraticMap ((ContinuousLinearMap.coeLM ℝ).comp (B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →L[ℝ] ℝ))

theorem quad_apply (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) : quad B v = B v v := rfl

/-- for a symmetric form the radical of the quadratic form is the radical of the form -/
theorem quad_radical (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (hs : ∀ u v, B u v = B v u) : (quad B).radical = rad B := by
  ext x
  rw [mem_rad]
  show (quad B x = 0 ∧ polarBilin (quad B) x = 0) ↔ _
  have hp : ∀ y, polarBilin (quad B) x y = 2 * B x y := fun y => by
    show quad B (x + y) - quad B x - quad B y = _
    simp only [quad_apply, map_add, ContinuousLinearMap.add_apply, hs y x]; ring
  constructor
  · rintro ⟨-, h⟩ y
    have := congrArg (fun f : (Fin n → ℝ) →ₗ[ℝ] ℝ => f y) h
    simp only [hp, LinearMap.zero_apply] at this
    linarith
  · intro h
    refine ⟨h x, LinearMap.ext fun y => ?_⟩
    rw [hp, h y, mul_zero, LinearMap.zero_apply]

/-- a subspace on which the form is positive definite stays so near a point -/
theorem posDef_near {X : Type*} [TopologicalSpace X] (G : X → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) {p : X} (hc : ContinuousAt G p)
    (P : Submodule ℝ (Fin n → ℝ)) (hpos : ((quad (G p)).restrict P).PosDef) : ∀ᶠ q in 𝓝 p, ((quad (G q)).restrict P).PosDef := by
  by_cases h0 : Module.finrank ℝ P = 0
  · refine Filter.Eventually.of_forall fun q v hv => absurd (Submodule.finrank_eq_zero.1 h0 ▸ v.2 : (v : Fin n → ℝ) ∈ (⊥ : Submodule ℝ _)) ?_
    rw [Submodule.mem_bot]; exact fun h => hv (Subtype.ext h)
  haveI : Nontrivial P := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h0)
  obtain ⟨w, hw⟩ := exists_ne (0 : P)
  have hne : (Metric.sphere (0 : P) 1).Nonempty :=
    ⟨‖w‖⁻¹ • w, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]⟩
  have hcont : Continuous fun u : P => G p (u : Fin n → ℝ) (u : Fin n → ℝ) := by fun_prop
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : P) 1).exists_isMinOn hne hcont.continuousOn
  have hu₀0 : u₀ ≠ 0 := fun h => by rw [h, mem_sphere_zero_iff_norm, norm_zero] at hu₀; exact zero_ne_one hu₀
  have hm : 0 < G p (u₀ : Fin n → ℝ) (u₀ : Fin n → ℝ) := hpos u₀ hu₀0
  filter_upwards [hc.eventually (Metric.ball_mem_nhds (G p) hm)] with q hq
  intro v hv
  show 0 < G q (v : Fin n → ℝ) (v : Fin n → ℝ)
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  set u : P := ‖v‖⁻¹ • v
  have hu : u ∈ Metric.sphere (0 : P) 1 := by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0]
  have hun : ‖(u : Fin n → ℝ)‖ = 1 := by rw [← mem_sphere_zero_iff_norm]; exact hu
  have h1 : G p (u₀ : Fin n → ℝ) u₀ ≤ G p (u : Fin n → ℝ) u := hmin hu
  have h2 : |G q (u : Fin n → ℝ) u - G p u u| < G p (u₀ : Fin n → ℝ) u₀ := by
    have h3 := ContinuousLinearMap.le_opNorm₂ (G q - G p) (u : Fin n → ℝ) (u : Fin n → ℝ)
    rw [hun, mul_one, mul_one] at h3
    simp only [ContinuousLinearMap.sub_apply] at h3
    rw [← Real.norm_eq_abs]
    rw [dist_eq_norm] at hq
    exact lt_of_le_of_lt h3 hq
  have h4 : 0 < G q (u : Fin n → ℝ) u := by
    have := (abs_lt.1 h2).1; linarith
  have e : (v : Fin n → ℝ) = ‖v‖ • (u : Fin n → ℝ) := by
    show (v : Fin n → ℝ) = ‖v‖ • ((‖v‖⁻¹ • v : P) : Fin n → ℝ)
    rw [Submodule.coe_smul, smul_smul, mul_inv_cancel₀ hv0, one_smul]
  rw [e, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  have : 0 < ‖v‖ := norm_pos_iff.2 hv
  positivity

/-- **the positive index does not drop near a point** -/
theorem sigPos_lower {X : Type*} [TopologicalSpace X] (G : X → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) {p : X} (hc : ContinuousAt G p) :
    ∀ᶠ q in 𝓝 p, sigPos (quad (G p)) ≤ sigPos (quad (G q)) := by
  obtain ⟨P, hP, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (quad (G p))
  filter_upwards [posDef_near G hc P hpos] with q hq
  rw [← hP]; exact le_sigPos_of_posDef (quad (G q)) hq

theorem quad_neg (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) : quad (-B) = -quad B := QuadraticMap.ext fun v => by simp [quad_apply]

/-- **the negative index does not drop near a point** -/
theorem sigNeg_lower {X : Type*} [TopologicalSpace X] (G : X → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) {p : X} (hc : ContinuousAt G p) :
    ∀ᶠ q in 𝓝 p, sigNeg (quad (G p)) ≤ sigNeg (quad (G q)) := by
  obtain ⟨P, hP, hpos⟩ := exists_finrank_eq_sigNeg_and_negDef (quad (G p))
  rw [← quad_neg] at hpos
  filter_upwards [posDef_near (fun q => -G q) hc.neg P hpos] with q hq
  rw [quad_neg] at hq
  rw [← hP]; exact le_sigNeg_of_negDef (quad (G q)) hq

/-- **On a connected stratum of constant rank the signature is constant** (l. 1500-1503): all the forms are related by changes of chart, degenerate or not -/
theorem signature_constant_rank {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (G : X → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (hc : Continuous G)
    (hs : ∀ x u v, G x u v = G x v u) {r : ℕ} (hr : ∀ x, Module.finrank ℝ (rad (G x)) = r) (x y : X) :
    sigPos (quad (G x)) = sigPos (quad (G y)) ∧ sigNeg (quad (G x)) = sigNeg (quad (G y)) ∧
      QuadraticMap.Equivalent (quad (G x)) (quad (G y)) := by
  have hsum : ∀ z, sigPos (quad (G z)) + sigNeg (quad (G z)) + r = n := fun z => by
    have := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := quad (G z))
    rwa [quad_radical _ (hs z), hr z, Module.finrank_fin_fun] at this
  let f : X → ℕ × ℕ := fun z => (sigPos (quad (G z)), sigNeg (quad (G z)))
  have hf : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun p => by
    filter_upwards [sigPos_lower G hc.continuousAt, sigNeg_lower G hc.continuousAt] with q h1 h2
    have e1 := hsum p
    have e2 := hsum q
    exact Prod.ext (show sigPos (quad (G q)) = sigPos (quad (G p)) by omega) (show sigNeg (quad (G q)) = sigNeg (quad (G p)) by omega)
  have he := hf.apply_eq_of_preconnectedSpace x y
  have h1 : sigPos (quad (G x)) = sigPos (quad (G y)) := congrArg Prod.fst he
  have h2 : sigNeg (quad (G x)) = sigNeg (quad (G y)) := congrArg Prod.snd he
  exact ⟨h1, h2, (orbit_labels _ _).2 ⟨h1, h2⟩⟩

/-- **The constant-rank theorem** (cited, as in the text, l. 1497): near every point of a set where a smooth field of forms has radical of constant dimension `r`, the radical has a smooth
frame (it is a smooth vector subbundle). -/
def Cited.ConstantRankKernel : Prop :=
  ∀ (n r : ℕ) (U : Set (Fin n → ℝ)) (G : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ), IsOpen U → ContDiffOn ℝ inf G U →
    (∀ p ∈ U, Module.finrank ℝ (rad (G p)) = r) → ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ e : Fin r → (Fin n → ℝ) → (Fin n → ℝ),
      (∀ i, ContDiffOn ℝ inf (e i) V) ∧ ∀ p ∈ V, LinearIndependent ℝ (fun i => e i p) ∧ ∀ i, e i p ∈ rad (G p)

/-- **(i) the radical is a smooth subbundle**: its frame spans it at every point -/
theorem radical_subbundle (hCR : Cited.ConstantRankKernel) {r : ℕ} (U : Set (Fin n → ℝ)) (hU : IsOpen U) (G : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
    (hG : ContDiffOn ℝ inf G U) (hr : ∀ p ∈ U, Module.finrank ℝ (rad (G p)) = r) (x : Fin n → ℝ) (hx : x ∈ U) :
    ∃ V ∈ 𝓝 x, ∃ e : Fin r → (Fin n → ℝ) → (Fin n → ℝ), (∀ i, ContDiffOn ℝ inf (e i) V) ∧
      ∀ p ∈ V ∩ U, Submodule.span ℝ (Set.range fun i => e i p) = rad (G p) := by
  obtain ⟨V, hV, e, hes, he⟩ := hCR n r U G hU hG hr x hx
  refine ⟨V, hV, e, hes, fun p ⟨hpV, hpU⟩ => ?_⟩
  obtain ⟨hli, hmem⟩ := he p hpV
  have hle : Submodule.span ℝ (Set.range fun i => e i p) ≤ rad (G p) := Submodule.span_le.2 fun _ ⟨i, hi⟩ => hi ▸ hmem i
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_span_eq_card hli, Fintype.card_fin, hr p hpU]

/-- **(ii) on a nondegenerate connected stratum**: `G` is a smooth field of nondegenerate forms of one signature -/
theorem nondegenerate_stratum {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (G : X → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (hc : Continuous G)
    (hs : ∀ x u v, G x u v = G x v u) (hd : ∀ x, rad (G x) = ⊥) (x y : X) : QuadraticMap.Equivalent (quad (G x)) (quad (G y)) :=
  (signature_constant_rank G hc hs (r := 0) (fun z => by rw [hd z, finrank_bot]) x y).2.2

/-- **The descended metric has the signature of the form.** If `G_p(u, v) = Ḡ(tr Dψ u, tr Dψ v)` with `Dψ` invertible (`physical_quotient`), the form `(b, b') ↦ Ḡ(tr b, tr b')`
is a bilinear form equivalent to `G_p`: it has the same positive and negative indices. -/
theorem descended_signature {k : ℕ} (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (hD : D.IsInvertible)
    (Gb : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (h : ∀ u v, B u v = Gb (tr k (D u)) (tr k (D v))) :
    ∃ Bd : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ, (∀ b b', Bd b b' = Gb (tr k b) (tr k b')) ∧ QuadraticMap.Equivalent (quad Bd) (quad B) := by
  obtain ⟨e, rfl⟩ := hD
  refine ⟨B.bilinearComp (e.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (e.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)), fun b b' => ?_, ⟨?_⟩⟩
  · simp [h]
  · exact { toLinearEquiv := e.symm.toLinearEquiv
            map_app' := fun v => by simp [quad_apply] }

/-- **and on a connected stratum of constant rank all the descended metrics have one signature** -/
theorem descended_signature_stratum {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (G : X → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (hc : Continuous G)
    (hs : ∀ x u v, G x u v = G x v u) {r : ℕ} (hr : ∀ x, Module.finrank ℝ (rad (G x)) = r) (x y : X) (Bx By : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
    (hx : QuadraticMap.Equivalent (quad Bx) (quad (G x))) (hy : QuadraticMap.Equivalent (quad By) (quad (G y))) : QuadraticMap.Equivalent (quad Bx) (quad By) :=
  hx.trans ((signature_constant_rank G hc hs hr x y).2.2.trans hy.symm)

end QEG.PaperI.LeafSpace
