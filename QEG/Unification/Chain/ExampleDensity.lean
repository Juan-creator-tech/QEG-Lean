module

public import QEG.Unification.Chain.Constants

/-!
# The example of the joint response: its density

The density `ℒ₀ = R + f_{μν}f^{μν}` on the jets, read in a world, satisfies the postulate (`world_single`), is the selected density with `c = z = 1`, `θ = 0` on every metric of either
signature (`selected_ex`), and reads the phase (`read_ex`). `ehD_reindex`: the scalar density under a renumbering of the coordinates.
-/

@[expose] public section

namespace QEG.Unification.Chain.Example

open MeasureTheory Matrix QEG.Connection QEG.PaperI QEG.PaperI.EH QEG.PaperII QEG.Unification.Grading Filter Topology

local notation "X" => (Fin 4 → ℝ)

/-- **The density of the example.** -/
noncomputable def L₀ (p : JPt 0) : ℝ := Con p.g⁻¹ (jR p.jets) + Con p.g⁻¹ (ff (jF p.jets))

theorem ff_smul (t : ℝ) (f : Ten 2) : ff (t • f) = t ^ 2 • ff f := by
  funext I; simp only [ff, Pi.smul_apply, smul_eq_mul]; ring

theorem Con_smul_right (t : ℝ) (W : M4) (T : Ten 4) : Con W (t • T) = t * Con W T := by
  simp only [Con_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Con_relab {B : M4} (hB : 0 < B.det) (g : M4) (T : Ten 4) : Con (Bᵀ * g * B)⁻¹ (pb B T) = Con g⁻¹ T := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.2 hB.ne'
  have hut : IsUnit Bᵀ.det := by rwa [det_transpose]
  rw [Con_pb, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  congr 1
  calc B * (B⁻¹ * (g⁻¹ * Bᵀ⁻¹)) * Bᵀ = (B * B⁻¹) * g⁻¹ * (Bᵀ⁻¹ * Bᵀ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_nonsing_inv _ hu, nonsing_inv_mul _ hut, Matrix.one_mul, Matrix.mul_one]

theorem L₀_relab {B : M4} (hB : 0 < B.det) (p : JPt 0) : L₀ (p.relab B) = L₀ p := by
  show Con (Bᵀ * p.g * B)⁻¹ (pb B (jR p.jets)) + Con (Bᵀ * p.g * B)⁻¹ (ff (pb B (jF p.jets))) = _
  rw [ff_pb, Con_relab hB, Con_relab hB]; rfl

theorem L₀_refine (t : ℝ) (p : JPt 0) : L₀ (p.refine t) = t ^ 2 * L₀ p := by
  have h1 : jR (p.refine t).jets = t ^ 2 • jR p.jets := by
    show t ^ (((k0 : Fin (0 + 2)) : ℕ) + 2) • p.jets.2 k0 = _; rfl
  have h2 : jF (p.refine t).jets = t • jF p.jets := by
    show t ^ (((k0 : Fin (0 + 2)) : ℕ) + 1) • p.jets.1 k0 = _
    rw [show ((k0 : Fin (0 + 2)) : ℕ) + 1 = 1 from rfl, pow_one]; rfl
  show Con p.g⁻¹ (jR (p.refine t).jets) + Con p.g⁻¹ (ff (jF (p.refine t).jets)) = _
  rw [h1, h2, ff_smul, Con_smul_right, Con_smul_right]; unfold L₀; ring

/-- **The world of the density satisfies the postulate.** -/
theorem world_single : (jointWorld Unit L₀).SingleSubstrate := by
  refine ratioWorld_single (fun _ a b h => ?_) (fun _ t => t ^ 2) (fun _ t ht => pow_ne_zero 2 ht.ne') fun _ t a b _ h => ?_
  · cases h with
    | relab B hB p => exact L₀_relab hB a
    | twist ξ σ p => rfl
  · have : b = JPt.refine t a := h
    rw [this]; exact L₀_refine t a

theorem L₀_regular (g : M4) : ContDiffAt ℝ 2 (fun j : Jets 0 => L₀ ⟨g, 0, 0, j⟩) 0 := by
  have e1 : ∀ I, ContDiff ℝ 2 fun j : Jets 0 => jR j I := fun I =>
    contDiff_pi.1 (contDiff_pi.1 contDiff_snd (k0 : Fin (0 + 2))) I
  have e2 : ∀ I, ContDiff ℝ 2 fun j : Jets 0 => jF j I := fun I =>
    contDiff_pi.1 (contDiff_pi.1 contDiff_fst (k0 : Fin (0 + 2))) I
  unfold L₀
  simp only [Con_eq, ff]
  exact ((ContDiff.sum fun I _ => contDiff_const.mul (e1 I)).add (ContDiff.sum fun I _ => contDiff_const.mul ((e2 _).mul (e2 _)))).contDiffAt

/-- on every symmetric nondegenerate metric it is `R + f²` -/
theorem L₀_eq {G : X → M4} (hs : ∀ x, (G x)ᵀ = G x) (hd : ∀ x, (G x).det ≠ 0) (a : Fin 4 → X → ℝ) (x : X) :
    L₀ (jpt 0 G a x) = QEG.Connection.scalar G x + fSq G a x := by
  rw [← Con_lowR G x (hs x) (hd x)]; rfl

theorem selected_ex {s : ℝ} (hs : s ^ 2 = 1) : Selected L₀ s 1 1 0 := fun G a hG x => by
  rw [L₀_eq (fun y => (hG.sheet y).symm) (fun y => (hG.sheet y).det_ne hs)]; ring

/-! ### the phase is read -/

/-- the connection `½ g(x, x) v` -/
noncomputable def a₀ (g : M4) (v : Fin 4 → ℝ) : Fin 4 → X → ℝ := fun ν x => (1 / 2 * ∑ i, ∑ j, g i j * (x i * x j)) * v ν

theorem a₀_cd (g : M4) (v : Fin 4 → ℝ) (ν : Fin 4) {k : WithTop ℕ∞} : ContDiff ℝ k (a₀ g v ν) :=
  (contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_const.mul ((contDiff_pi.1 contDiff_id i).mul (contDiff_pi.1 contDiff_id j)))).mul contDiff_const

theorem pd_coord (i : Fin 4) (x : X) : HasFDerivAt (fun y : X => y i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x := hasFDerivAt_apply i x

theorem a₀_dd {g : M4} (hg : gᵀ = g) (v : Fin 4 → ℝ) (ν μ : Fin 4) (x : X) : dd (a₀ g v ν) μ x = (∑ j, g μ j * x j) * v ν := by
  have hs : ∀ i j, g i j = g j i := fun i j => congrFun (congrFun hg j) i
  have h : HasFDerivAt (a₀ g v ν) _ x := ((HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
    (((pd_coord i x).mul (pd_coord j x)).const_mul (g i j))).const_mul (1 / 2)).mul_const (v ν)
  show fderiv ℝ (a₀ g v ν) x (Pi.single μ 1) = _
  rw [h.fderiv]
  simp [Pi.single_apply, Finset.sum_add_distrib]
  have e : ∑ i, g i μ * x i = ∑ j, g μ j * x j := Finset.sum_congr rfl fun i _ => by rw [hs]
  rw [e]; ring

/-- **On a constant metric of the signature the phase is read.** -/
theorem read_ex {s : ℝ} (hs : s ^ 2 = 1) {g : M4} (hg : OnSheet s g) : ∃ a φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ 2 (a ν)) ∧ (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) ∧
    (∀ ν, HasCompactSupport (φ ν)) ∧ deriv (phaseVar L₀ (fun _ => g) (fun _ _ => 0) a φ) 0 ≠ 0 := by
  have hgs := hg.symm
  have hu : IsUnit g.det := (hg.det_ne hs).isUnit
  have hG : SheetField s fun _ : X => g := ⟨fun _ _ => contDiff_const, fun _ => hg⟩
  let v : Fin 4 → ℝ := Pi.single 0 1
  by_contra hno
  push Not at hno
  have hst := (maxwell_iff (selected_ex hs) hs hG (fun ν => a₀_cd g v ν) fun _ => continuous_const).1 fun φ h1 h2 => hno _ φ (fun ν => a₀_cd g v ν) h1 h2
  have hW : ∀ (x : X) μ, ∑ ρ, g⁻¹ μ ρ * ∑ j, g ρ j * x j = x μ := fun x μ => by
    have h : g⁻¹ *ᵥ (g *ᵥ x) = x := by rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
    exact congrFun h μ
  set C : ℝ := -4 * 1 * Real.sqrt |g.det| with hC
  have hC0 : C ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (abs_pos.2 (hg.det_ne hs))).ne'
  have hf : ∀ μ ν, fdens (fun _ : X => C) (invF fun _ : X => g) (a₀ g v) μ ν = fun y => C * (y μ * (g⁻¹ *ᵥ v) ν - (g⁻¹ *ᵥ v) μ * y ν) := fun μ ν => by
    funext y
    unfold fdens curv
    congr 1
    show ∑ ρ, ∑ σ, g⁻¹ μ ρ * g⁻¹ ν σ * (dd (a₀ g v σ) ρ y - dd (a₀ g v ρ) σ y) = _
    simp only [a₀_dd hgs]
    have e1 : ∑ ρ, ∑ σ, g⁻¹ μ ρ * g⁻¹ ν σ * ((∑ j, g ρ j * y j) * v σ - (∑ j, g σ j * y j) * v ρ) =
        (∑ ρ, g⁻¹ μ ρ * ∑ j, g ρ j * y j) * (∑ σ, g⁻¹ ν σ * v σ) - (∑ ρ, g⁻¹ μ ρ * v ρ) * ∑ σ, g⁻¹ ν σ * ∑ j, g σ j * y j := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [e1, hW, hW]; rfl
  have hd : ∀ μ ν, PaperII.dd (fdens (fun _ : X => C) (invF fun _ : X => g) (a₀ g v) μ ν) μ 0 = C * ((g⁻¹ *ᵥ v) ν - (g⁻¹ *ᵥ v) μ * if ν = μ then 1 else 0) := fun μ ν => by
    rw [hf]
    have h : HasFDerivAt (fun y : X => C * (y μ * (g⁻¹ *ᵥ v) ν - (g⁻¹ *ᵥ v) μ * y ν)) _ 0 :=
      (((pd_coord μ 0).mul_const ((g⁻¹ *ᵥ v) ν)).sub ((pd_coord ν 0).const_mul ((g⁻¹ *ᵥ v) μ))).const_mul C
    show fderiv ℝ (fun y : X => C * (y μ * (g⁻¹ *ᵥ v) ν - (g⁻¹ *ᵥ v) μ * y ν)) 0 (Pi.single μ 1) = _
    rw [h.fderiv]
    simp [Pi.single_apply]
  have hz : ∀ ν, (g⁻¹ *ᵥ v) ν = 0 := fun ν => by
    have h := hst ν 0
    have h' : ∑ μ, PaperII.dd (fdens (fun _ : X => C) (invF fun _ : X => g) (a₀ g v) μ ν) μ 0 = 0 := h
    simp only [hd, ← Finset.mul_sum, Finset.sum_sub_distrib] at h'
    have h2 := (mul_eq_zero.1 h').resolve_left hC0
    simp at h2
    linarith
  have h3 : v = 0 := by
    have : g *ᵥ (g⁻¹ *ᵥ v) = v := by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    rw [← this, show g⁻¹ *ᵥ v = 0 from funext hz, mulVec_zero]
  have := congrFun h3 0
  simp [v] at this

/-! ### renumbering -/

section reindex
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)

/-- a metric in the renumbered chart -/
def reG (G : (κ → ℝ) → Matrix κ κ ℝ) : (ι → ℝ) → Matrix ι ι ℝ := fun y => (G fun i => y (e.symm i)).submatrix e e

theorem pd_re (F : (κ → ℝ) → ℝ) (μ : ι) (y : ι → ℝ) : pd (fun y : ι → ℝ => F fun i => y (e.symm i)) μ y = pd F (e μ) fun i => y (e.symm i) := by
  let L : (ι → ℝ) ≃L[ℝ] (κ → ℝ) := (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toContinuousLinearEquiv
  have h : pd (fun y => F (L y)) μ y = fderiv ℝ F (L y) (L (Pi.single μ 1)) := by
    unfold pd
    show fderiv ℝ (F ∘ L) y _ = _
    rw [L.comp_right_fderiv]; rfl
  refine h.trans ?_
  have h2 : L (Pi.single μ 1) = Pi.single (e μ) 1 := by
    funext i
    show (Pi.single μ (1 : ℝ) : ι → ℝ) (e.symm i) = _
    simp only [Pi.single_apply, Equiv.symm_apply_eq]
  rw [h2]; rfl

theorem chr_re (G : (κ → ℝ) → Matrix κ κ ℝ) (y : ι → ℝ) (ρ μ ν : ι) : christoffel (reG e G) y ρ μ ν = christoffel G (fun i => y (e.symm i)) (e ρ) (e μ) (e ν) := by
  unfold christoffel
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : ∀ a b μ, pd (fun y => reG e G y a b) μ y = pd (fun y => G y (e a) (e b)) (e μ) fun i => y (e.symm i) := fun a b μ => pd_re e (fun z => G z (e a) (e b)) μ y
  rw [h1, h1, h1]
  congr 1
  show ((G _).submatrix e e)⁻¹ ρ σ = _
  rw [inv_submatrix_equiv]; rfl

theorem ehD_re (G : (κ → ℝ) → Matrix κ κ ℝ) (y : ι → ℝ) :
    Real.sqrt |(reG e G y).det| * QEG.Connection.scalar (reG e G) y =
      Real.sqrt |(G fun i => y (e.symm i)).det| * QEG.Connection.scalar G fun i => y (e.symm i) := by
  have h0 : (reG e G y).det = (G fun i => y (e.symm i)).det := det_submatrix_equiv_self e _
  have h1 : ∀ ρ μ ν κ', pd (fun y => christoffel (reG e G) y ρ μ ν) κ' y = pd (fun y => christoffel G y (e ρ) (e μ) (e ν)) (e κ') fun i => y (e.symm i) := fun ρ μ ν κ' => by
    simp only [chr_re]
    exact pd_re e (fun z => christoffel G z (e ρ) (e μ) (e ν)) κ' y
  have h2 : ∀ ρ σ μ ν, riemann (reG e G) y ρ σ μ ν = riemann G (fun i => y (e.symm i)) (e ρ) (e σ) (e μ) (e ν) := fun ρ σ μ ν => by
    unfold riemann
    rw [h1, h1]
    congr 1
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun l _ => by simp only [chr_re]
  rw [h0]
  congr 1
  unfold QEG.Connection.scalar ricci
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← e.sum_comp]
  simp only [h2]
  congr 1
  show ((G _).submatrix e e)⁻¹ σ ν = _
  rw [inv_submatrix_equiv]; rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem integral_re (F : (κ → ℝ) → ℝ) : ∫ y : ι → ℝ, F (fun i => y (e.symm i)) = ∫ x, F x := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : κ => ℝ) e
  rw [← h.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine congrArg F (funext fun i => ?_)
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, e.symm_apply_apply]

end reindex

end QEG.Unification.Chain.Example
