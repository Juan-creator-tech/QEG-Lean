module

public import Mathlib
public import QEG.Unification.Independence
public import QEG.PaperII.PhaseClosure

/-!
# Two independent readings on the radiative spaces (Theorem 4.3)

The weights are derived, not assumed. A rotation `R(θ)` of the transverse plane acts on the
symmetric traceless tensors `Sym²₀(ℝ²)` (the transverse traceless block, `tt_quotient`) by
`s ↦ R s Rᵀ`, which is multiplication by `e^{2iθ}` in the coordinate `p + i q`
(`strain_weight_two`), and on transverse vectors by multiplication by `e^{iθ}`
(`vector_weight_one`). At the null momentum `k₀ = (1,0,0,1)` the radiative connection plane
`ℋ_ph(k₀)` (transverse potentials modulo the gauge direction, of dimension two by
`radiative_modes_two`) is the plane of transverse polarizations, and the rotation about `k₀`,
induced on the quotient, has weight one (`polEquiv`, `rotPh`, `phase_weight_one`). No nonzero
linear map between the two planes commutes with the rotations (`no_equivariant_strain_vector`,
`no_equivariant_vector_strain`, `no_equivariant_TT_ph`). The radiative content
`ℋ_rad = ℋ_TT ⊕ ℋ_ph` has real dimension `2 + 2` (`radiative_content_dim`), with complementary
blocks (`radiative_blocks_compl`).
-/

@[expose] public section

namespace QEG.Unification

open Complex Module QEG.PaperII

/-! ### The transverse plane and its rotations -/

/-- The rotation by `θ` of the transverse plane orthogonal to the null momentum. -/
noncomputable def rotM (θ : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

/-! ### The tensor block: symmetric traceless tensors of the plane, weight two -/

/-- Symmetric traceless tensors of the transverse plane, `Sym²₀(ℝ²)`: the transverse
traceless block, the kernel of the Fierz–Pauli operator at a null momentum modulo relabellings
(`tt_quotient`). -/
def sym0 : Submodule ℝ (Fin 2 → Fin 2 → ℝ) where
  carrier := {s | s 0 1 = s 1 0 ∧ s 0 0 + s 1 1 = 0}
  add_mem' := by
    rintro s t ⟨hs1, hs2⟩ ⟨ht1, ht2⟩
    exact ⟨by simp [hs1, ht1], by simp only [Pi.add_apply]; linarith⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c s ⟨hs1, hs2⟩
    refine ⟨by simp [hs1], ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, hs2, mul_zero]

/-- The tensor `[[p, q], [q, -p]] ↦ p + i q`. -/
def sym0Equiv : sym0 ≃ₗ[ℝ] ℂ where
  toFun s := ⟨(s : Fin 2 → Fin 2 → ℝ) 0 0, (s : Fin 2 → Fin 2 → ℝ) 0 1⟩
  map_add' s t := by apply Complex.ext <;> simp
  map_smul' c s := by apply Complex.ext <;> simp
  invFun z := ⟨![![z.re, z.im], ![z.im, -z.re]], by simp, by simp⟩
  left_inv s := by
    obtain ⟨s, h1, h2⟩ := s
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h1] <;> linarith
  right_inv z := by apply Complex.ext <;> simp

theorem finrank_sym0 : finrank ℝ sym0 = 2 := by
  rw [sym0Equiv.finrank_eq, Complex.finrank_real_complex]

/-- The rotation acts on tensors by `s ↦ R s Rᵀ`. -/
noncomputable def rotT (θ : ℝ) (s : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun a b => ∑ c, ∑ d, rotM θ a c * s c d * rotM θ b d

theorem rotT_mem (θ : ℝ) {s : Fin 2 → Fin 2 → ℝ} (hs : s ∈ sym0) : rotT θ s ∈ sym0 := by
  obtain ⟨h1, h2⟩ := hs
  have h11 : s 1 1 = - s 0 0 := by linarith
  refine ⟨?_, ?_⟩
  · simp [rotT, rotM, Fin.sum_univ_two, h1]; ring
  · simp only [rotT, rotM, Fin.sum_univ_two, h11, h1]
    simp
    ring

/-- The rotation of the tensor block. -/
noncomputable def rotS (θ : ℝ) : sym0 →ₗ[ℝ] sym0 where
  toFun s := ⟨rotT θ s, rotT_mem θ s.2⟩
  map_add' s t := by
    ext a b; simp [rotT, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c s := by
    ext a b; simp [rotT]; ring

theorem rot_re (n : ℤ) (θ : ℝ) (z : ℂ) :
    (rot n θ z).re = Real.cos (n * θ) * z.re - Real.sin (n * θ) * z.im := by
  simp only [rot, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

theorem rot_im (n : ℤ) (θ : ℝ) (z : ℂ) :
    (rot n θ z).im = Real.cos (n * θ) * z.im + Real.sin (n * θ) * z.re := by
  simp only [rot, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

/-- **The strain has weight two** (Theorem 4.3): in the coordinate `p + i q`, the rotation by
`θ` acts on symmetric traceless tensors as multiplication by `e^{2iθ}`. -/
theorem strain_weight_two (θ : ℝ) (s : sym0) :
    sym0Equiv (rotS θ s) = rot 2 θ (sym0Equiv s) := by
  obtain ⟨s, h1, h2⟩ := s
  have h11 : s 1 1 = - s 0 0 := by linarith
  apply Complex.ext
  · rw [rot_re]
    simp only [sym0Equiv, rotS, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, rotT, rotM,
      Fin.sum_univ_two]
    push_cast
    simp [h1, h11, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination (-(s 0 0)) * Real.sin_sq_add_cos_sq θ
  · rw [rot_im]
    simp only [sym0Equiv, rotS, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, rotT, rotM,
      Fin.sum_univ_two]
    push_cast
    simp [h1, h11, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination (-(s 1 0)) * Real.sin_sq_add_cos_sq θ

/-! ### The connection block: transverse vectors, weight one -/

/-- A transverse vector `(v₁, v₂) ↦ v₁ + i v₂`. -/
def vecEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] ℂ where
  toFun v := ⟨v 0, v 1⟩
  map_add' v w := by apply Complex.ext <;> simp
  map_smul' c v := by apply Complex.ext <;> simp
  invFun z := ![z.re, z.im]
  left_inv v := by ext a; fin_cases a <;> simp
  right_inv z := by apply Complex.ext <;> simp

/-- The rotation of transverse vectors, `v ↦ R v`. -/
noncomputable def rotV (θ : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v a := ∑ c, rotM θ a c * v c
  map_add' v w := by ext a; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by ext a; simp [Finset.mul_sum]; ring_nf

/-- **The radiative connection has weight one** (Theorem 4.3). -/
theorem vector_weight_one (θ : ℝ) (v : Fin 2 → ℝ) :
    vecEquiv (rotV θ v) = rot 1 θ (vecEquiv v) := by
  apply Complex.ext
  · rw [rot_re]; simp [vecEquiv, rotV, rotM, Fin.sum_univ_two]; ring
  · rw [rot_im]; simp [vecEquiv, rotV, rotM, Fin.sum_univ_two]; ring

/-- **No equivariant map between the two readings** (Theorem 4.3): no nonzero linear map from the
symmetric traceless tensors to the transverse vectors commutes with the rotations about the null
momentum. -/
theorem no_equivariant_strain_vector (L : sym0 →ₗ[ℝ] (Fin 2 → ℝ))
    (hL : ∀ θ s, L (rotS θ s) = rotV θ (L s)) : L = 0 := by
  let L' : ℂ →ₗ[ℝ] ℂ := vecEquiv.toLinearMap ∘ₗ L ∘ₗ sym0Equiv.symm.toLinearMap
  have hL' : ∀ θ z, L' (rot 2 θ z) = rot 1 θ (L' z) := by
    intro θ z
    have : rot 2 θ z = sym0Equiv (rotS θ (sym0Equiv.symm z)) := by
      rw [strain_weight_two, LinearEquiv.apply_symm_apply]
    simp only [L', LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, this,
      LinearEquiv.symm_apply_apply, hL, vector_weight_one]
  have h0 := no_equivariant_two_one L' hL'
  ext s a
  have := congrArg (fun M => vecEquiv.symm (M (sym0Equiv s))) h0
  simp only [L', LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.symm_apply_apply, LinearMap.zero_apply, map_zero] at this
  simp [this]

/-- No nonzero linear map from the transverse vectors to the tensors commutes with the rotations. -/
theorem no_equivariant_vector_strain (L : (Fin 2 → ℝ) →ₗ[ℝ] sym0)
    (hL : ∀ θ v, L (rotV θ v) = rotS θ (L v)) : L = 0 := by
  let L' : ℂ →ₗ[ℝ] ℂ := sym0Equiv.toLinearMap ∘ₗ L ∘ₗ vecEquiv.symm.toLinearMap
  have hL' : ∀ θ z, L' (rot 1 θ z) = rot 2 θ (L' z) := by
    intro θ z
    have : rot 1 θ z = vecEquiv (rotV θ (vecEquiv.symm z)) := by
      rw [vector_weight_one, LinearEquiv.apply_symm_apply]
    simp only [L', LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, this,
      LinearEquiv.symm_apply_apply, hL, strain_weight_two]
  have h0 := no_equivariant_one_two L' hL'
  refine LinearMap.ext fun v => ?_
  have h1 : L' (vecEquiv v) = 0 := by rw [h0]; rfl
  simp only [L', LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.symm_apply_apply] at h1
  simpa using h1

/-! ### The connection block at a null momentum -/

/-- A nonzero future null momentum along the third axis, `k₀ = (1, 0, 0, 1)`. -/
def k₀ : Fin 4 → ℝ := ![1, 0, 0, 1]

theorem k₀_ne : k₀ ≠ 0 := by
  intro h; have := congrFun h 0; simp [k₀] at this

theorem k₀_null : etaPair k₀ k₀ = 0 := by simp [etaPair, k₀]

/-- The transverse potentials `k₀ · a = 0`. -/
abbrev Ttr : Submodule ℝ (Fin 4 → ℝ) := LinearMap.ker (etaPair k₀)

/-- The gauge direction inside the transverse potentials. -/
abbrev Ngauge : Submodule ℝ Ttr := (Submodule.span ℝ {k₀}).comap Ttr.subtype

/-- **The radiative connection plane** `ℋ_ph(k₀)`: transverse potentials modulo the gauge
direction. -/
abbrev Hph := Ttr ⧸ Ngauge

theorem finrank_Hph : finrank ℝ Hph = 2 := radiative_modes_two k₀ k₀_ne k₀_null

/-- A transverse polarization `(a₁, a₂)` as the potential `(0, a₁, a₂, 0)`. -/
def polT : (Fin 2 → ℝ) →ₗ[ℝ] Ttr where
  toFun a := ⟨![0, a 0, a 1, 0], by simp [etaPair, k₀]⟩
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' c a := by ext i; fin_cases i <;> simp

/-- The class of a transverse polarization in `ℋ_ph(k₀)`. -/
def polQ : (Fin 2 → ℝ) →ₗ[ℝ] Hph := Ngauge.mkQ ∘ₗ polT

theorem polQ_injective : Function.Injective polQ := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have hm : polT a ∈ Ngauge := (Submodule.Quotient.mk_eq_zero _).mp ha
  rw [Submodule.mem_comap, Submodule.mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  simp [polT, k₀] at h0 h1 h2
  subst h0
  ext i; fin_cases i <;> simp_all

/-- `ℋ_ph(k₀)` is the plane of transverse polarizations. -/
noncomputable def polEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] Hph :=
  LinearEquiv.ofBijective polQ ⟨polQ_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_Hph, finrank_fin_fun])).mp polQ_injective⟩

/-- The rotation by `θ` about the momentum `k₀` (in the plane of the first two spatial axes). -/
noncomputable def rotK (θ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![v 0, Real.cos θ * v 1 - Real.sin θ * v 2, Real.sin θ * v 1 + Real.cos θ * v 2, v 3]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring

theorem rotK_Ttr (θ : ℝ) (v : Fin 4 → ℝ) (hv : v ∈ Ttr) : rotK θ v ∈ Ttr := by
  simp only [LinearMap.mem_ker, etaPair, k₀, rotK] at hv ⊢
  simpa using hv

/-- The rotation of the transverse potentials. -/
noncomputable def rotTtr (θ : ℝ) : Ttr →ₗ[ℝ] Ttr := (rotK θ).restrict (rotK_Ttr θ)

theorem rotTtr_gauge (θ : ℝ) : Ngauge ≤ Ngauge.comap (rotTtr θ) := by
  intro x hx
  rw [Submodule.mem_comap] at hx
  rw [Submodule.mem_comap, Submodule.mem_comap]
  rw [Submodule.mem_span_singleton] at hx ⊢
  obtain ⟨c, hc⟩ := hx
  refine ⟨c, ?_⟩
  show c • k₀ = rotK θ x
  rw [show (x : Fin 4 → ℝ) = c • k₀ from hc.symm]
  ext i; fin_cases i <;> simp [rotK, k₀]

/-- **The rotation about the momentum acting on `ℋ_ph(k₀)`**, induced on the quotient. -/
noncomputable def rotPh (θ : ℝ) : Hph →ₗ[ℝ] Hph := Ngauge.mapQ Ngauge (rotTtr θ) (rotTtr_gauge θ)

theorem rotPh_polQ (θ : ℝ) (a : Fin 2 → ℝ) : rotPh θ (polQ a) = polQ (rotV θ a) := by
  simp only [rotPh, polQ, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
    Submodule.mapQ_apply]
  congr 1
  ext i; fin_cases i <;> simp [rotTtr, rotK, polT, rotV, rotM, Fin.sum_univ_two] <;> ring

/-- **The radiative connection has weight one at the null momentum** (Theorem 4.3): in the
coordinate `a₁ + i a₂` of `ℋ_ph(k₀)`, the rotation about `k₀` is multiplication by `e^{iθ}`. -/
theorem phase_weight_one (θ : ℝ) (x : Hph) :
    vecEquiv (polEquiv.symm (rotPh θ x)) = rot 1 θ (vecEquiv (polEquiv.symm x)) := by
  obtain ⟨a, rfl⟩ := polEquiv.surjective x
  have : rotPh θ (polEquiv a) = polEquiv (rotV θ a) := rotPh_polQ θ a
  rw [this, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, vector_weight_one]

/-- **No equivariant map from the strain plane to the radiative connection plane** (Theorem 4.3). -/
theorem no_equivariant_TT_ph (L : sym0 →ₗ[ℝ] Hph)
    (hL : ∀ θ s, L (rotS θ s) = rotPh θ (L s)) : L = 0 := by
  let L' : sym0 →ₗ[ℝ] (Fin 2 → ℝ) := polEquiv.symm.toLinearMap ∘ₗ L
  have hL' : ∀ θ s, L' (rotS θ s) = rotV θ (L' s) := by
    intro θ s
    obtain ⟨a, ha⟩ := polEquiv.surjective (L s)
    simp only [L', LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, hL, ← ha]
    rw [show rotPh θ (polEquiv a) = polEquiv (rotV θ a) from rotPh_polQ θ a,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have h0 := no_equivariant_strain_vector L' hL'
  refine LinearMap.ext fun s => ?_
  have h1 : L' s = 0 := by rw [h0]; rfl
  simp only [L', LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply] at h1
  simpa using h1

/-! ### The radiative content -/

/-- **The radiative content** `ℋ_rad(k₀) = ℋ_TT(k₀) ⊕ ℋ_ph(k₀)` (Theorem 4.3): the
transverse traceless block and the radiative connection plane, of real dimension `2 + 2`. -/
abbrev Hrad := sym0 × Hph

theorem radiative_content_dim : finrank ℝ Hrad = 4 := by
  rw [Module.finrank_prod, finrank_sym0, finrank_Hph]

/-- The tensor block and the connection block are complementary in the radiative content. -/
theorem radiative_blocks_compl :
    IsCompl (LinearMap.range (LinearMap.inl ℝ sym0 Hph))
      (LinearMap.range (LinearMap.inr ℝ sym0 Hph)) := by
  exact LinearMap.isCompl_range_inl_inr (R := ℝ) (M := sym0) (M₂ := Hph)

end QEG.Unification
