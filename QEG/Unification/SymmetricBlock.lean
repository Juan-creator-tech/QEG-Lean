module

public import QEG.Unification.SelectedDensity
public import QEG.Derived
public import QEG.FPGeneral
public import QEG.PaperII.EinsteinSeed

/-!
# The metric block on symmetric tensors: its kernel is the Fierz–Pauli kernel

The metric perturbations are symmetric tensors. On `SymT`, a metric block that is a nonzero
multiple of the Fierz–Pauli pairing `(u, u') ↦ Σ E(u)_{μν} u'_{μν}` (the reference tensor block of
the carrier form, Fierz–Pauli by the uniqueness of its coefficients, `FPGeneral.fp_unique_null`,
`lgen_eq_LFP`, with the common modulus `κ ≠ 0`): a block that is `c ≠ 0` times the polarization of
the Fierz–Pauli action has the Fierz–Pauli kernel (`fp_block_kernel`).
Theorem 4.3 then holds with the metric configurations symmetric and the kernel of the metric block
derived (`radiative_joint_symmetric`).
-/

@[expose] public section

namespace QEG.Unification.Joint

open Module QEG.Unification QEG.PaperII QEG.TT QEG.Principle

/-- Symmetric tensors in null coordinates. -/
def SymT : Submodule ℝ (Idx 2 → Idx 2 → ℝ) where
  carrier := {h | Symm h}
  add_mem' := by rintro h h' hs hs' μ ν; simp [hs μ ν, hs' μ ν]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by rintro c h hs μ ν; simp [hs μ ν]

/-- The Fierz–Pauli kernel among symmetric tensors. -/
def KerFPs : Submodule ℝ SymT := (KerFP 1).comap SymT.subtype

/-- The two descriptions of the Fierz–Pauli kernel agree. -/
def kerFPsEquiv : KerFPs ≃ₗ[ℝ] KerFP (n := 2) 1 where
  toFun u := ⟨u.1.1, u.2⟩
  invFun h := ⟨⟨h.1, h.2.1⟩, h.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem G_symm' (μ ν : Idx 2) : G μ ν = G ν μ := by
  rcases μ with a | A <;> rcases ν with b | B <;> simp [G, eq_comm]

theorem E_symm (h : Idx 2 → Idx 2 → ℝ) (μ ν : Idx 2) : E 1 h ν μ = E 1 h μ ν := by
  unfold E; rw [G_symm' ν μ]; ring

/-- The Fierz–Pauli image of a symmetric tensor, as a symmetric tensor. -/
noncomputable def Es (u : SymT) : SymT := ⟨fun μ ν => E 1 (u : Idx 2 → Idx 2 → ℝ) μ ν, fun μ ν => (E_symm _ μ ν).symm⟩

/-- **The kernel of the metric block is the Fierz–Pauli kernel** when the block is `c ≠ 0` times
the polarization of the Fierz–Pauli action, its second variation (`stationary_iff_euler`). -/
theorem fp_block_kernel (blk : SymT →ₗ[ℝ] SymT →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (hblk : ∀ u u' : SymT, blk u u' = c * pol 1 (u : Idx 2 → Idx 2 → ℝ) u') :
    LinearMap.ker blk = KerFPs := by
  ext u
  simp only [LinearMap.mem_ker, KerFPs, Submodule.mem_comap, Submodule.coe_subtype]
  have key := stationary_iff_euler (n := 2) (by norm_num) 1 one_ne_zero
    (u : Idx 2 → Idx 2 → ℝ) u.2
  constructor
  · intro h
    refine ⟨u.2, key.1 fun δ hδ => ?_⟩
    have e := hblk u ⟨δ, hδ⟩
    rw [h, LinearMap.zero_apply] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hc
  · rintro ⟨-, hE⟩
    apply LinearMap.ext
    intro u'
    rw [hblk, key.2 hE u' u'.2, mul_zero]
    rfl

/-- **Theorem 4.3 on symmetric metric configurations.** The metric configurations are symmetric
tensors; the metric block of the second variation of the total action is `c ≠ 0` times the
Fierz–Pauli pairing, so its kernel is the Fierz–Pauli kernel (`fp_block_kernel`); the phase action
is the selected quadratic form with the phase block of the carrier form. The joint kernel is
`KerFP × {k₀·a = 0}`, and modulo relabellings and changes of phase origin it is `sym0 × Hph`. -/
theorem radiative_joint_symmetric {n : ℕ} (hn : 1 ≤ n)
    (S₀ : SymT → ℝ) (S₂ : SymT → (Fin 4 → ℝ) → ℝ)
    (hquad : ∀ G', ∃ q' : Matrix (Fin 6) (Fin 6) ℝ, ∀ v, S₂ G' v = quad q' (coords (wedge k₀ v)))
    (G : SymT) (q : Matrix (Fin 6) (Fin 6) ℝ) (hs : ∀ a b, q a b = q b a)
    (hinv : LorentzStageInv2 n (fun t : Tensor2 => quad q (coords t.A)))
    (hG : ∀ v, S₂ G v = quad q (coords (wedge k₀ v)))
    (κ : ℝ) (hκ : κ ≠ 0) (Kph : (Fin 4 → ℝ) → ℝ) (hK : ∃ v, Kph v ≠ 0)
    (hblock : ∀ v, S₂ G v = κ * Kph v)
    (h₀ : ∀ u, DifferentiableAt ℝ (fun s : ℝ => S₀ (G + s • u)) 0)
    (h₂ : ∀ u v, DifferentiableAt ℝ (fun s : ℝ => S₂ (G + s • u) v) 0)
    {B : SymT × (Fin 4 → ℝ) →ₗ[ℝ] SymT × (Fin 4 → ℝ) →ₗ[ℝ] ℝ}
    (hB : IsHessian (totalAction S₀ S₂) (G, 0) B) {c : ℝ} (hc : c ≠ 0)
    (hFPform : ∀ u u' : SymT, blk₁ B u u' = c * pol 1 (u : Idx 2 → Idx 2 → ℝ) u') :
    LinearMap.ker B = KerFPs.prod Ttr ∧
      Nonempty (((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) ≃ₗ[ℝ] Hrad) ∧
      finrank ℝ ((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) = 4 := by
  have hS : ∀ G' v (t : ℝ), S₂ G' (t • v) = t ^ 2 * S₂ G' v := by
    intro G' v t
    obtain ⟨q', hq'⟩ := hquad G'
    rw [hq', hq', quad_wedge_smul]
  have hne := phase_block_ne_zero (S₂ G) κ Kph hκ hK hblock
  have hq : q 3 3 ≠ 0 := q33_ne_zero hn q hs hinv k₀ (by
    obtain ⟨v, hv⟩ := hne; exact ⟨v, by rw [← hG]; exact hv⟩)
  have hS₂ : S₂ G = maxL (-2 * q 3 3) k₀ 0 := by
    funext v; rw [hG, selected_plane_wave hn q hs hinv]
  have hZ : (-2 * q 3 3) ≠ 0 := by intro h; apply hq; linarith
  have hM : ∀ v v', B (0, v) (0, v') = -(-2 * q 3 3) * etaPair (Mop v) v' := by
    intro v v'
    rw [hB]
    have e : ∀ s t : ℝ, totalAction S₀ S₂ ((G, 0) + s • (0, v) + t • (0, v')) =
        S₀ G + maxL (-2 * q 3 3) k₀ 0 (s • v + t • v') := by
      intro s t; simp [totalAction, hS₂]
    simp only [secondVar, e, deriv_const_add, maxL_secondVar]
    simp only [Mop, etaPair, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hM' : LinearMap.ker (blk₂ B) = Ttr := ker_maxwell_form hZ _ fun v v' => by
    simpa [blk₂] using hM v v'
  refine ⟨by rw [hessian_ker_split S₀ S₂ hS G h₀ h₂ hB, fp_block_kernel _ hc hFPform, hM'],
    ⟨(ttEquiv₂ one_ne_zero).prodCongr (LinearEquiv.refl ℝ Hph)⟩, ?_⟩
  rw [((ttEquiv₂ one_ne_zero).prodCongr (LinearEquiv.refl ℝ Hph)).finrank_eq]
  exact radiative_content_dim

/-- **The metric block from the relabelling invariance of the general quadratic action**
(Paper I, Prop. 7.2 and its Fierz–Pauli corollary). If the metric block is the first variation of
the general quadratic action `L_a = a₁ I₁ + a₂ I₂ + a₃ I₃ + a₄ I₄` at the null momentum, and that
action is invariant under relabellings at every momentum, then `a = a₄ (-1, 2, -2, 1)`
(`fp_unique_null`), `L_a = a₄ L_FP` on symmetric tensors (`lgen_eq_LFP`), and the block is `a₄` times
the polarization of the Fierz–Pauli action. -/
theorem fp_block_from_gauge (blk : SymT →ₗ[ℝ] SymT →ₗ[ℝ] ℝ) (a : Fin 4 → ℝ)
    (hgauge : ∀ (k ξ : Idx 2 → ℝ) (H : Matrix (Idx 2) (Idx 2) ℝ), Matrix.transpose H = H →
      FPGeneral.Lgen (M := FPGeneral.Gm 2) a k (H + FPGeneral.gaugeM k ξ) -
        FPGeneral.Lgen (M := FPGeneral.Gm 2) a k H -
        FPGeneral.Lgen (M := FPGeneral.Gm 2) a k (FPGeneral.gaugeM k ξ) = 0)
    (hblk : ∀ u u' : SymT, blk u u' =
      FPGeneral.Lgen (M := FPGeneral.Gm 2) a (kl 1) (Matrix.of fun μ ν => u.1 μ ν + u'.1 μ ν) -
      FPGeneral.Lgen (M := FPGeneral.Gm 2) a (kl 1) (Matrix.of u.1) -
      FPGeneral.Lgen (M := FPGeneral.Gm 2) a (kl 1) (Matrix.of u'.1)) :
    ∀ u u' : SymT, blk u u' = a 3 * pol 1 (u : Idx 2 → Idx 2 → ℝ) u' := by
  obtain ⟨h0, h1, h2⟩ := FPGeneral.fp_unique_null (n := 2) a hgauge
  have hlin : ∀ H, FPGeneral.Lgen (M := FPGeneral.Gm 2) a (kl 1) H =
      a 3 * FPGeneral.Lgen (M := FPGeneral.Gm 2) ![-1, 2, -2, 1] (kl 1) H := by
    intro H
    simp only [FPGeneral.Lgen, h0, h1, h2]
    simp
    ring
  intro u u'
  have hsum : Symm (fun μ ν => u.1 μ ν + u'.1 μ ν) := fun μ ν => by
    show u.1 μ ν + u'.1 μ ν = u.1 ν μ + u'.1 ν μ
    rw [u.2 μ ν, u'.2 μ ν]
  rw [hblk, hlin, hlin, hlin, FPGeneral.lgen_eq_LFP 1 _ hsum, FPGeneral.lgen_eq_LFP 1 _ u.2,
    FPGeneral.lgen_eq_LFP 1 _ u'.2]
  simp only [pol]
  ring

/-- **Theorem 4.3 with the metric block from relabelling invariance.** The metric block is the
common modulus `κ ≠ 0` times the first variation of a nonzero general quadratic action at the null
momentum, invariant under relabellings at every momentum. Its coefficients are then Fierz–Pauli
(`fp_block_from_gauge`), the block is `κ a₄ ≠ 0` times the Fierz–Pauli polarization, and the joint
kernel and radiative content follow (`radiative_joint_symmetric`). -/
theorem radiative_joint_gauge {n : ℕ} (hn : 1 ≤ n)
    (S₀ : SymT → ℝ) (S₂ : SymT → (Fin 4 → ℝ) → ℝ)
    (hquad : ∀ G', ∃ q' : Matrix (Fin 6) (Fin 6) ℝ, ∀ v, S₂ G' v = quad q' (coords (wedge k₀ v)))
    (G : SymT) (q : Matrix (Fin 6) (Fin 6) ℝ) (hs : ∀ a b, q a b = q b a)
    (hinv : LorentzStageInv2 n (fun t : Tensor2 => quad q (coords t.A)))
    (hG : ∀ v, S₂ G v = quad q (coords (wedge k₀ v)))
    (κ : ℝ) (hκ : κ ≠ 0) (Kph : (Fin 4 → ℝ) → ℝ) (hK : ∃ v, Kph v ≠ 0)
    (hblock : ∀ v, S₂ G v = κ * Kph v)
    (h₀ : ∀ u, DifferentiableAt ℝ (fun s : ℝ => S₀ (G + s • u)) 0)
    (h₂ : ∀ u v, DifferentiableAt ℝ (fun s : ℝ => S₂ (G + s • u) v) 0)
    {B : SymT × (Fin 4 → ℝ) →ₗ[ℝ] SymT × (Fin 4 → ℝ) →ₗ[ℝ] ℝ}
    (hB : IsHessian (totalAction S₀ S₂) (G, 0) B)
    (a : Fin 4 → ℝ) (ha : a ≠ 0)
    (hgauge : ∀ (k ξ : Idx 2 → ℝ) (H : Matrix (Idx 2) (Idx 2) ℝ), Matrix.transpose H = H →
      FPGeneral.Lgen (M := FPGeneral.Gm 2) a k (H + FPGeneral.gaugeM k ξ) -
        FPGeneral.Lgen (M := FPGeneral.Gm 2) a k H -
        FPGeneral.Lgen (M := FPGeneral.Gm 2) a k (FPGeneral.gaugeM k ξ) = 0)
    (hmetric : ∀ u u' : SymT, blk₁ B u u' = κ *
      (FPGeneral.Lgen (M := FPGeneral.Gm 2) a (kl 1) (Matrix.of fun μ ν => u.1 μ ν + u'.1 μ ν) -
      FPGeneral.Lgen (M := FPGeneral.Gm 2) a (kl 1) (Matrix.of u.1) -
      FPGeneral.Lgen (M := FPGeneral.Gm 2) a (kl 1) (Matrix.of u'.1))) :
    LinearMap.ker B = KerFPs.prod Ttr ∧
      Nonempty (((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) ≃ₗ[ℝ] Hrad) ∧
      finrank ℝ ((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) = 4 := by
  obtain ⟨h0, h1, h2⟩ := FPGeneral.fp_unique_null (n := 2) a hgauge
  have ha3 : a 3 ≠ 0 := by
    intro h3; apply ha; funext i; fin_cases i <;> simp [h0, h1, h2, h3]
  let blk' : SymT →ₗ[ℝ] SymT →ₗ[ℝ] ℝ := κ⁻¹ • blk₁ B
  have hb' := fp_block_from_gauge blk' a hgauge (fun u u' => by
    simp only [blk', LinearMap.smul_apply, hmetric, smul_eq_mul]; field_simp)
  refine radiative_joint_symmetric hn S₀ S₂ hquad G q hs hinv hG κ hκ Kph hK hblock h₀ h₂ hB
    (c := κ * a 3) (mul_ne_zero hκ ha3) (fun u u' => ?_)
  have e := hb' u u'
  simp only [blk', LinearMap.smul_apply, smul_eq_mul] at e
  calc blk₁ B u u' = κ * (κ⁻¹ * blk₁ B u u') := by field_simp
    _ = _ := by rw [e]; ring

theorem Gm_symm : Matrix.transpose (FPGeneral.Gm 2) = FPGeneral.Gm 2 := by
  ext μ ν; simp [FPGeneral.Gm, Matrix.transpose_apply, G_symm']

theorem of_symm (u : SymT) : Matrix.transpose (Matrix.of (u : Idx 2 → Idx 2 → ℝ)) = Matrix.of u.1 := by
  ext μ ν; simp [Matrix.transpose_apply]; exact (u.2 μ ν).symm

/-- **Theorem 4.3 with the metric block the second variation of the Einstein–Hilbert density.**
The metric block is the common modulus `κ` times the polarization of the quadratic
Einstein–Hilbert action at the null momentum, its second variation. Its coefficients are `½(-1, 2, -2, 1)`
(`einstein_quadratic_eq_fp`), it is invariant under relabellings (`fp_invariant_general`), and the
joint kernel and radiative content follow (`radiative_joint_gauge`). -/
theorem radiative_joint_einstein {n : ℕ} (hn : 1 ≤ n)
    (S₀ : SymT → ℝ) (S₂ : SymT → (Fin 4 → ℝ) → ℝ)
    (hquad : ∀ G', ∃ q' : Matrix (Fin 6) (Fin 6) ℝ, ∀ v, S₂ G' v = quad q' (coords (wedge k₀ v)))
    (G : SymT) (q : Matrix (Fin 6) (Fin 6) ℝ) (hs : ∀ a b, q a b = q b a)
    (hinv : LorentzStageInv2 n (fun t : Tensor2 => quad q (coords t.A)))
    (hG : ∀ v, S₂ G v = quad q (coords (wedge k₀ v)))
    (κ : ℝ) (hκ : κ ≠ 0) (Kph : (Fin 4 → ℝ) → ℝ) (hK : ∃ v, Kph v ≠ 0)
    (hblock : ∀ v, S₂ G v = κ * Kph v)
    (h₀ : ∀ u, DifferentiableAt ℝ (fun s : ℝ => S₀ (G + s • u)) 0)
    (h₂ : ∀ u v, DifferentiableAt ℝ (fun s : ℝ => S₂ (G + s • u) v) 0)
    {B : SymT × (Fin 4 → ℝ) →ₗ[ℝ] SymT × (Fin 4 → ℝ) →ₗ[ℝ] ℝ}
    (hB : IsHessian (totalAction S₀ S₂) (G, 0) B)
    (hmetric : ∀ u u' : SymT, blk₁ B u u' = κ *
      (PaperII.einsteinQuad (FPGeneral.Gm 2) (kl 1) (Matrix.of fun μ ν => u.1 μ ν + u'.1 μ ν) -
      PaperII.einsteinQuad (FPGeneral.Gm 2) (kl 1) (Matrix.of u.1) -
      PaperII.einsteinQuad (FPGeneral.Gm 2) (kl 1) (Matrix.of u'.1))) :
    LinearMap.ker B = KerFPs.prod Ttr ∧
      Nonempty (((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) ≃ₗ[ℝ] Hrad) ∧
      finrank ℝ ((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) = 4 := by
  have ha : (![-(1/2), 1, -1, 1/2] : Fin 4 → ℝ) = ![-(1/2), 2 * (1/2), -2 * (1/2), 1/2] := by
    norm_num
  refine radiative_joint_gauge hn S₀ S₂ hquad G q hs hinv hG κ hκ Kph hK hblock h₀ h₂ hB
    ![-(1/2), 1, -1, 1/2] (fun h => by simpa using congrFun h 3) (fun k ξ H hH => ?_)
    (fun u u' => ?_)
  · rw [ha, FPGeneral.fp_invariant_general Gm_symm (1/2) k ξ H hH]; ring
  · have hsum : Matrix.transpose (Matrix.of fun μ ν => u.1 μ ν + u'.1 μ ν) =
        Matrix.of fun μ ν => u.1 μ ν + u'.1 μ ν := by
      ext μ ν; simp [Matrix.transpose_apply, u.2 μ ν, u'.2 μ ν]
    rw [hmetric, PaperII.einstein_quadratic_eq_fp _ Gm_symm _ _ hsum,
      PaperII.einstein_quadratic_eq_fp _ Gm_symm _ _ (of_symm u),
      PaperII.einstein_quadratic_eq_fp _ Gm_symm _ _ (of_symm u')]

/-- The polar form of the quadratic Einstein action, `b(H, K) = tr(M H M R¹K) - ½ tr(MH) tr(M R¹K)`. -/
noncomputable def ehPolar (H K : Matrix (Idx 2) (Idx 2) ℝ) : ℝ :=
  Matrix.trace (FPGeneral.Gm 2 * H * FPGeneral.Gm 2 * PaperII.ricci1 (FPGeneral.Gm 2) (kl 1) K) -
    (1 / 2) * Matrix.trace (FPGeneral.Gm 2 * H) *
      Matrix.trace (FPGeneral.Gm 2 * PaperII.ricci1 (FPGeneral.Gm 2) (kl 1) K)

theorem ricci1_add (H K : Matrix (Idx 2) (Idx 2) ℝ) :
    PaperII.ricci1 (FPGeneral.Gm 2) (kl 1) (H + K) =
      PaperII.ricci1 (FPGeneral.Gm 2) (kl 1) H + PaperII.ricci1 (FPGeneral.Gm 2) (kl 1) K := by
  simp only [PaperII.ricci1, Matrix.add_mulVec, Matrix.vecMulVec_add, Matrix.add_vecMulVec,
    Matrix.trace_add, Matrix.mul_add, smul_add, add_smul]
  module

theorem ricci1_smul (c : ℝ) (H : Matrix (Idx 2) (Idx 2) ℝ) :
    PaperII.ricci1 (FPGeneral.Gm 2) (kl 1) (c • H) = c • PaperII.ricci1 (FPGeneral.Gm 2) (kl 1) H := by
  simp only [PaperII.ricci1, Matrix.smul_mulVec, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  module

theorem ehPolar_add_left (H H' K : Matrix (Idx 2) (Idx 2) ℝ) :
    ehPolar (H + H') K = ehPolar H K + ehPolar H' K := by
  simp only [ehPolar, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]; ring

theorem ehPolar_add_right (H K K' : Matrix (Idx 2) (Idx 2) ℝ) :
    ehPolar H (K + K') = ehPolar H K + ehPolar H K' := by
  simp only [ehPolar, ricci1_add, Matrix.mul_add, Matrix.trace_add]; ring

theorem ehPolar_smul_left (c : ℝ) (H K : Matrix (Idx 2) (Idx 2) ℝ) :
    ehPolar (c • H) K = c * ehPolar H K := by
  simp only [ehPolar, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring

theorem ehPolar_smul_right (c : ℝ) (H K : Matrix (Idx 2) (Idx 2) ℝ) :
    ehPolar H (c • K) = c * ehPolar H K := by
  simp only [ehPolar, ricci1_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring

theorem einsteinQuad_eq_polar (H : Matrix (Idx 2) (Idx 2) ℝ) :
    PaperII.einsteinQuad (FPGeneral.Gm 2) (kl 1) H = ehPolar H H := rfl

/-- **The second variation of a quadratic action.** For `S(X) = c + κ b(X, X)` with `b` bilinear,
`∂_s∂_t S(G + s u + t u')|₀ = κ (b(u, u') + b(u', u))`. -/
theorem quad_action_secondVar (κ c : ℝ) (G u u' : Matrix (Idx 2) (Idx 2) ℝ) :
    deriv (fun s : ℝ => deriv (fun t : ℝ =>
      c + κ * ehPolar (G + s • u + t • u') (G + s • u + t • u')) 0) 0 =
      κ * (ehPolar u u' + ehPolar u' u) := by
  have expand : ∀ s t : ℝ, ehPolar (G + s • u + t • u') (G + s • u + t • u') =
      ehPolar G G + s * (ehPolar G u + ehPolar u G) + s ^ 2 * ehPolar u u +
        t * (ehPolar G u' + ehPolar u' G + s * (ehPolar u u' + ehPolar u' u)) +
        t ^ 2 * ehPolar u' u' := by
    intro s t
    simp only [ehPolar_add_left, ehPolar_add_right, ehPolar_smul_left, ehPolar_smul_right]; ring
  have e : ∀ s : ℝ, (fun t : ℝ => c + κ * ehPolar (G + s • u + t • u') (G + s • u + t • u')) =
      fun t => (c + κ * (ehPolar G G + s * (ehPolar G u + ehPolar u G) + s ^ 2 * ehPolar u u)) +
        κ * (ehPolar G u' + ehPolar u' G + s * (ehPolar u u' + ehPolar u' u)) * t +
        κ * ehPolar u' u' * t ^ 2 := by
    intro s; funext t; rw [expand]; ring
  simp_rw [e, deriv_quad]
  have e2 : (fun s : ℝ => κ * (ehPolar G u' + ehPolar u' G + s * (ehPolar u u' + ehPolar u' u))) =
      fun s => κ * (ehPolar G u' + ehPolar u' G) + κ * (ehPolar u u' + ehPolar u' u) * s + 0 * s ^ 2 := by
    funext s; ring
  rw [e2, deriv_quad]

/-- **Theorem 4.3 with the metric action the quadratic Einstein–Hilbert action.** The metric part
of the total action is a constant plus `κ` times the quadratic Einstein action on symmetric tensors;
the metric block of its second variation is then `κ` times the polarization of that action
(`quad_action_secondVar`), and `radiative_joint_einstein` applies. -/
theorem radiative_joint_action {n : ℕ} (hn : 1 ≤ n)
    (S₀ : SymT → ℝ) (S₂ : SymT → (Fin 4 → ℝ) → ℝ)
    (hquad : ∀ G', ∃ q' : Matrix (Fin 6) (Fin 6) ℝ, ∀ v, S₂ G' v = quad q' (coords (wedge k₀ v)))
    (G : SymT) (q : Matrix (Fin 6) (Fin 6) ℝ) (hs : ∀ a b, q a b = q b a)
    (hinv : LorentzStageInv2 n (fun t : Tensor2 => quad q (coords t.A)))
    (hG : ∀ v, S₂ G v = quad q (coords (wedge k₀ v)))
    (κ : ℝ) (hκ : κ ≠ 0) (Kph : (Fin 4 → ℝ) → ℝ) (hK : ∃ v, Kph v ≠ 0)
    (hblock : ∀ v, S₂ G v = κ * Kph v) (c₀ : ℝ)
    (hS₀ : ∀ G' : SymT, S₀ G' = c₀ + κ * PaperII.einsteinQuad (FPGeneral.Gm 2) (kl 1) (Matrix.of G'.1))
    (h₂ : ∀ u v, DifferentiableAt ℝ (fun s : ℝ => S₂ (G + s • u) v) 0)
    {B : SymT × (Fin 4 → ℝ) →ₗ[ℝ] SymT × (Fin 4 → ℝ) →ₗ[ℝ] ℝ}
    (hB : IsHessian (totalAction S₀ S₂) (G, 0) B) :
    LinearMap.ker B = KerFPs.prod Ttr ∧
      Nonempty (((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) ≃ₗ[ℝ] Hrad) ∧
      finrank ℝ ((KerFP (n := 2) 1 ⧸ GaugeFP 1) × Hph) = 4 := by
  have hS20 : ∀ G', S₂ G' 0 = 0 := fun G' => by
    obtain ⟨q', hq'⟩ := hquad G'
    rw [hq']; simp only [quad, coords, wedge]
    simp [Fin.sum_univ_succ]
  have hof : ∀ (X Y : SymT) (s t : ℝ), Matrix.of (X + s • Y + t • (0 : SymT) : SymT).1 =
      Matrix.of X.1 + s • Matrix.of Y.1 := by
    intro X Y s t; ext μ ν; simp
  have hof2 : ∀ (X u u' : SymT) (s t : ℝ), (Matrix.of ((X + s • u + t • u' : SymT) : Idx 2 → Idx 2 → ℝ)) =
      Matrix.of X.1 + s • Matrix.of u.1 + t • Matrix.of u'.1 := by
    intro X u u' s t; ext μ ν; simp
  have h₀ : ∀ u, DifferentiableAt ℝ (fun s : ℝ => S₀ (G + s • u)) 0 := by
    intro u
    have e : (fun s : ℝ => S₀ (G + s • u)) = fun s =>
        (c₀ + κ * ehPolar (Matrix.of G.1) (Matrix.of G.1)) +
          κ * (ehPolar (Matrix.of G.1) (Matrix.of u.1) + ehPolar (Matrix.of u.1) (Matrix.of G.1)) * s +
          κ * ehPolar (Matrix.of u.1) (Matrix.of u.1) * s ^ 2 := by
      funext s
      rw [hS₀, einsteinQuad_eq_polar]
      have : Matrix.of ((G + s • u : SymT) : Idx 2 → Idx 2 → ℝ) = Matrix.of G.1 + s • Matrix.of u.1 := by
        ext μ ν; simp
      rw [this]
      simp only [ehPolar_add_left, ehPolar_add_right, ehPolar_smul_left, ehPolar_smul_right]; ring
    rw [e]; fun_prop
  refine radiative_joint_einstein hn S₀ S₂ hquad G q hs hinv hG κ hκ Kph hK hblock h₀ h₂ hB
    (fun u u' => ?_)
  have hb : blk₁ B u u' = secondVar (totalAction S₀ S₂) (G, 0) (u, 0) (u', 0) := hB _ _
  rw [hb]
  have e : ∀ s t : ℝ, totalAction S₀ S₂ ((G, 0) + s • (u, 0) + t • (u', 0)) =
      c₀ + κ * ehPolar (Matrix.of G.1 + s • Matrix.of u.1 + t • Matrix.of u'.1)
        (Matrix.of G.1 + s • Matrix.of u.1 + t • Matrix.of u'.1) := by
    intro s t
    simp only [totalAction, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
      add_zero, hS20, hS₀, einsteinQuad_eq_polar, hof2]
  simp only [secondVar, e, quad_action_secondVar]
  simp only [← einsteinQuad_eq_polar] at *
  rw [show Matrix.of (fun μ ν => u.1 μ ν + u'.1 μ ν) = Matrix.of u.1 + Matrix.of u'.1 by
    ext; simp]
  simp only [einsteinQuad_eq_polar, ehPolar_add_left, ehPolar_add_right]
  ring

end QEG.Unification.Joint
