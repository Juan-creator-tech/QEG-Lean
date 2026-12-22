module

public import Mathlib
public import QEG.FPGeneral

@[expose] public section

/-!
# Paper I, Theorem «Physical quotient»: the radical of the Fierz–Pauli symbol, in any dimension

For a nondegenerate symmetric comparison `M` on covectors (any signature, dimension `D ≥ 3`) and a
covector `k`, the radical of the Fierz–Pauli form `Lgen ![-1, 2, -2, 1] k` on symmetric tensors is
computed without choosing a frame.

* `fp_polar`: the polar form is `2 tr(𝓔(H) H')` with the symmetric Euler operator `eul`.
* `eul_offshell`: off the cone (`k·Mk ≠ 0`) the radical is exactly the relabellings `k ⊙ ξ`, so the
  complement carries no second pole.
* `eul_null`: on the cone (`k ≠ 0`, `k·Mk = 0`) the radical is `{H : H(Mk) = ½ tr(MH) k}`.
* `physical_quotient_dim`: on the cone, radical modulo relabellings has dimension
  `D(D+1)/2 − 2D`, which is `2` for `D = 4`.
-/

namespace QEG.PaperI.Radical

open Matrix QEG.FPGeneral Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (k : ι → ℝ)

/-- The Euler operator of the Fierz–Pauli form at `k`. -/
def eul (H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (-(k2 M k)) • (M * H * M) + gaugeM (M *ᵥ k) (M *ᵥ (H *ᵥ (M *ᵥ k))) -
    (M * H).trace • vecMulVec (M *ᵥ k) (M *ᵥ k) -
    ((M *ᵥ k) ⬝ᵥ (H *ᵥ (M *ᵥ k))) • M + (k2 M k * (M * H).trace) • M

theorem gaugeM_transpose (a b : ι → ℝ) : (gaugeM a b)ᵀ = gaugeM a b := by
  ext i j; simp [gaugeM, vecMulVec_apply]; ring

variable {M k}

theorem eul_symm (hM : Mᵀ = M) {H : Matrix ι ι ℝ} (hH : Hᵀ = H) : (eul M k H)ᵀ = eul M k H := by
  have h1 : (M * H * M)ᵀ = M * H * M := by simp [transpose_mul, hM, hH, Matrix.mul_assoc]
  have h2 : (vecMulVec (M *ᵥ k) (M *ᵥ k))ᵀ = vecMulVec (M *ᵥ k) (M *ᵥ k) := by
    ext i j; simp [vecMulVec_apply]; ring
  simp only [eul, transpose_add, transpose_sub, transpose_smul, gaugeM_transpose, h1, h2, hM]

/-- **The polar form of the Fierz–Pauli symbol.** -/
theorem fp_polar (hM : Mᵀ = M) {H H' : Matrix ι ι ℝ} (hH : Hᵀ = H) (hH' : H'ᵀ = H') :
    Lgen (M := M) ![-1, 2, -2, 1] k (H + H') - Lgen (M := M) ![-1, 2, -2, 1] k H -
      Lgen (M := M) ![-1, 2, -2, 1] k H' = 2 * (H' * eul M k H).trace := by
  set v := M *ᵥ k with hv
  have t1 : (H' * (M * H * M)).trace = (M * H * M * H').trace := trace_mul_comm _ _
  have t1' : (M * H' * M * H).trace = (M * H * M * H').trace := by
    rw [show M * H' * M * H = (M * H') * (M * H) by simp [Matrix.mul_assoc], trace_mul_comm]
    simp [Matrix.mul_assoc]
  have t2 : (H' * gaugeM v (M *ᵥ (H *ᵥ v))).trace = 2 * ((H' *ᵥ v) ⬝ᵥ (M *ᵥ (H *ᵥ v))) := by
    rw [gaugeM, Matrix.mul_add, trace_add, trace_mul_vmv, trace_mul_vmv, dot_sym H' hH' v,
      dotProduct_comm]; ring
  have t3 : (H' * vecMulVec v v).trace = v ⬝ᵥ (H' *ᵥ v) := trace_mul_vmv _ _ _
  have t4 : (H' * M).trace = (M * H').trace := trace_mul_comm _ _
  have hE : (H' * eul M k H).trace = -(k2 M k) * (M * H * M * H').trace +
      2 * ((H' *ᵥ v) ⬝ᵥ (M *ᵥ (H *ᵥ v))) - (M * H).trace * (v ⬝ᵥ (H' *ᵥ v)) -
      (v ⬝ᵥ (H *ᵥ v)) * (M * H').trace + k2 M k * (M * H).trace * (M * H').trace := by
    simp only [eul, ← hv, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, trace_add, trace_sub,
      trace_smul, smul_eq_mul, t1, t2, t3, t4]
  have hs : (H *ᵥ v) ⬝ᵥ (M *ᵥ (H' *ᵥ v)) = (H' *ᵥ v) ⬝ᵥ (M *ᵥ (H *ᵥ v)) := dot_sym M hM _ _
  rw [hE]
  simp only [Lgen, I1, I2, I3, I4, ← hv, Matrix.mul_add, Matrix.add_mul, trace_add, add_mulVec,
    mulVec_add, dotProduct_add, add_dotProduct, t1', hs]
  simp [Matrix.cons_val_zero]
  ring

/-- A symmetric matrix trace-orthogonal to every symmetric matrix is zero. -/
theorem sym_trace_zero {E : Matrix ι ι ℝ} (hE : Eᵀ = E)
    (h : ∀ H' : Matrix ι ι ℝ, H'ᵀ = H' → (H' * E).trace = 0) : E = 0 := by
  have h0 := h E hE
  have h1 : (Eᵀ * E).trace = 0 := by rw [hE]; exact h0
  have := (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := E)).mp
    (by rw [conjTranspose_eq_transpose_of_trivial]; exact h1)
  exact this

/-- **The radical of the form is the kernel of the Euler operator.** -/
theorem radical_iff (hM : Mᵀ = M) {H : Matrix ι ι ℝ} (hH : Hᵀ = H) :
    (∀ H' : Matrix ι ι ℝ, H'ᵀ = H' → Lgen (M := M) ![-1, 2, -2, 1] k (H + H') -
      Lgen (M := M) ![-1, 2, -2, 1] k H - Lgen (M := M) ![-1, 2, -2, 1] k H' = 0) ↔
      eul M k H = 0 := by
  constructor
  · intro h
    refine sym_trace_zero (eul_symm hM hH) fun H' hH' => ?_
    have := h H' hH'
    rw [fp_polar hM hH hH'] at this
    linarith
  · intro h H' hH'
    rw [fp_polar hM hH hH', h, Matrix.mul_zero, trace_zero, mul_zero]

/-- A symmetric product of two covectors has rank at most two, so in dimension `≥ 3` it is a
multiple of a nondegenerate form only when the multiple is zero. -/
theorem gauge_rank (hdet : M.det ≠ 0) (hD : 3 ≤ Fintype.card ι) (a b : ι → ℝ) (s : ℝ)
    (h : gaugeM a b = s • M) : s = 0 := by
  let f : (ι → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.mulVecLin (Matrix.of ![a, b])
  have hker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hx' : f x = 0 := hx
  have ha : a ⬝ᵥ x = 0 := by have := congrFun hx' 0; simpa [f, mulVec] using this
  have hb : b ⬝ᵥ x = 0 := by have := congrFun hx' 1; simpa [f, mulVec] using this
  have h1 := congrArg (· *ᵥ x) h
  simp only [gauge_mulVec, ha, hb, zero_smul, add_zero, smul_mulVec] at h1
  rcases smul_eq_zero.mp h1.symm with h2 | h2
  · exact h2
  · exact absurd (Matrix.eq_zero_of_mulVec_eq_zero hdet h2) hx0

theorem gauge_zero {a b : ι → ℝ} (ha : a ≠ 0) (h : gaugeM a b = 0) : b = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  simp only [Pi.zero_apply] at hi
  have he : ∀ j l, a j * b l + b j * a l = 0 := fun j l => by
    have := congrFun (congrFun h j) l
    simpa [gaugeM, vecMulVec_apply] using this
  have hbi : b i = 0 := by
    have := he i i
    have h2 : 2 * (a i * b i) = 0 := by linarith
    simpa [hi] using h2
  funext j
  have := he i j
  rw [hbi, zero_mul, add_zero] at this
  exact (mul_eq_zero.mp this).resolve_left hi

theorem mulVec_ne (hdet : M.det ≠ 0) (hk : k ≠ 0) : M *ᵥ k ≠ 0 := fun h =>
  hk (Matrix.eq_zero_of_mulVec_eq_zero hdet h)

/-- **The radical on the cone.** -/
theorem eul_null (hM : Mᵀ = M) (hdet : M.det ≠ 0) (hD : 3 ≤ Fintype.card ι) (hk : k ≠ 0)
    (hn : k2 M k = 0) {H : Matrix ι ι ℝ} (hH : Hᵀ = H) :
    eul M k H = 0 ↔ H *ᵥ (M *ᵥ k) = ((M * H).trace / 2) • k := by
  set v := M *ᵥ k with hv
  set τ := (M * H).trace with hτ
  have hform : eul M k H = gaugeM v (M *ᵥ (H *ᵥ v) - (τ / 2) • v) - (v ⬝ᵥ (H *ᵥ v)) • M := by
    ext i j
    simp only [eul, hn, neg_zero, zero_smul, zero_mul, zero_add, ← hv, gaugeM,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.zero_apply, hτ]
    ring
  constructor
  · intro h
    rw [hform, sub_eq_zero] at h
    have hs := gauge_rank hdet hD _ _ _ h
    rw [hs, zero_smul] at h
    have h2 := gauge_zero (mulVec_ne hdet hk) h
    have h3 : M *ᵥ (H *ᵥ v - (τ / 2) • k) = 0 := by rw [mulVec_sub, mulVec_smul]; exact h2
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet h3)
  · intro h
    have h1 : M *ᵥ (H *ᵥ v) - (τ / 2) • v = 0 := by rw [h, mulVec_smul, sub_self]
    have h2 : v ⬝ᵥ (H *ᵥ v) = 0 := by
      rw [h, dotProduct_smul, dotProduct_comm]
      have : k ⬝ᵥ v = 0 := hn
      rw [this, smul_zero]
    rw [hform, h1, h2, zero_smul, sub_zero]
    ext i j; simp [gaugeM, vecMulVec_apply]

/-- **The radical off the cone is the relabelling orbit.** -/
theorem eul_offshell (hM : Mᵀ = M) (hdet : M.det ≠ 0) (hD : 3 ≤ Fintype.card ι)
    (hq : k2 M k ≠ 0) {H : Matrix ι ι ℝ} (hH : Hᵀ = H) :
    eul M k H = 0 ↔ ∃ ξ, H = gaugeM k ξ := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hMi : (M⁻¹)ᵀ = M⁻¹ := by rw [transpose_nonsing_inv, hM]
  have e1 : M⁻¹ * M = 1 := nonsing_inv_mul M hu
  have e2 : M * M⁻¹ = 1 := mul_nonsing_inv M hu
  constructor
  · intro h
    set v := M *ᵥ k with hv
    set q := k2 M k with hqd
    set τ := (M * H).trace with hτ
    set s := v ⬝ᵥ (H *ᵥ v) with hs
    have hvk : M⁻¹ *ᵥ v = k := by rw [hv, mulVec_mulVec, e1, one_mulVec]
    have hvw : M⁻¹ *ᵥ (M *ᵥ (H *ᵥ v)) = H *ᵥ v := by rw [mulVec_mulVec, e1, one_mulVec]
    -- the trace of the equation
    have htr := congrArg (fun X => (M⁻¹ * X).trace) h
    have t1 : (M⁻¹ * (M * H * M)).trace = τ := by
      rw [show M⁻¹ * (M * H * M) = (M⁻¹ * M) * (H * M) by simp [Matrix.mul_assoc], e1,
        Matrix.one_mul, trace_mul_comm]
    have t2 : (M⁻¹ * gaugeM v (M *ᵥ (H *ᵥ v))).trace = 2 * s := by
      rw [gaugeM, Matrix.mul_add, trace_add, trace_mul_vmv, trace_mul_vmv, hvk, hvw, hs,
        dotProduct_comm (M *ᵥ (H *ᵥ v)) k, dot_sym M hM k, dotProduct_comm]
      ring
    have t3 : (M⁻¹ * vecMulVec v v).trace = q := by
      rw [trace_mul_vmv, hvk, dotProduct_comm]; rfl
    have t4 : (M⁻¹ * M).trace = Fintype.card ι := by rw [e1, trace_one]
    simp only [eul, ← hv, ← hqd, ← hτ, ← hs, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
      trace_add, trace_sub, trace_smul, smul_eq_mul, t1, t2, t3, t4, Matrix.mul_zero,
      trace_zero] at htr
    have hD2 : ((Fintype.card ι : ℝ) - 2) ≠ 0 := by
      have : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hD
      linarith
    have hsq : s = q * τ := by
      have : ((Fintype.card ι : ℝ) - 2) * (q * τ - s) = 0 := by linear_combination htr
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hD2
      · linarith
    -- solve for `H`
    have hE : q • (M * H * M) = gaugeM v (M *ᵥ (H *ᵥ v)) - τ • vecMulVec v v := by
      have h' := h
      simp only [eul, ← hv, ← hqd, ← hτ, ← hs, hsq] at h'
      have : q • (M * H * M) - (gaugeM v (M *ᵥ (H *ᵥ v)) - τ • vecMulVec v v) = 0 := by
        rw [← neg_eq_zero, ← h']; module
      exact sub_eq_zero.mp this
    have hconj : ∀ a b : ι → ℝ, M⁻¹ * vecMulVec a b * M⁻¹ = vecMulVec (M⁻¹ *ᵥ a) (M⁻¹ *ᵥ b) := by
      intro a b
      rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hMi]
    have hH2 : q • H = gaugeM k (H *ᵥ v) - τ • vecMulVec k k := by
      have h5 := congrArg (fun X => M⁻¹ * X * M⁻¹) hE
      simp only [gaugeM, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, hconj, hvk, hvw] at h5
      rw [show M⁻¹ * (M * H * M) * M⁻¹ = (M⁻¹ * M) * H * (M * M⁻¹) by simp [Matrix.mul_assoc],
        e1, e2, Matrix.one_mul, Matrix.mul_one] at h5
      exact h5
    refine ⟨q⁻¹ • (H *ᵥ v - (τ / 2) • k), ?_⟩
    have hH3 : H = q⁻¹ • (gaugeM k (H *ᵥ v) - τ • vecMulVec k k) := by
      rw [← hH2, smul_smul, inv_mul_cancel₀ hq, one_smul]
    refine hH3.trans ?_
    ext i j
    simp only [gaugeM, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨ξ, rfl⟩
    refine (radical_iff hM hH).mp fun H' hH' => ?_
    have h := firstVar_general (M := M) hM ![-1, 2, -2, 1] k ξ H' hH'
    rw [add_comm (gaugeM k ξ) H']
    have : Lgen (M := M) ![-1, 2, -2, 1] k (H' + gaugeM k ξ) -
        Lgen (M := M) ![-1, 2, -2, 1] k H' - Lgen (M := M) ![-1, 2, -2, 1] k (gaugeM k ξ) = 0 := by
      rw [h]; simp; ring
    linarith

/-! ## Dimensions on the cone -/

variable (ι) in
/-- Symmetric tensors. -/
def symT : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {H | Hᵀ = H}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at *; rw [transpose_add, ha, hb]
  zero_mem' := transpose_zero
  smul_mem' := fun c a ha => by simp only [Set.mem_setOf_eq] at *; rw [transpose_smul, ha]

variable (M k) in
/-- `H ↦ H(Mk) − ½ tr(MH) k`. -/
noncomputable def coneMap : symT ι →ₗ[ℝ] (ι → ℝ) where
  toFun H := H.1 *ᵥ (M *ᵥ k) - ((M * H.1).trace / 2) • k
  map_add' a b := by
    simp only [Submodule.coe_add, add_mulVec, Matrix.mul_add, trace_add, add_div, add_smul]; abel
  map_smul' c a := by
    simp only [Submodule.coe_smul, smul_mulVec, Matrix.mul_smul, trace_smul, smul_eq_mul,
      RingHom.id_apply, smul_sub, smul_smul, mul_div_assoc]

variable (k) in
/-- The relabellings `ξ ↦ k ⊙ ξ`. -/
def gaugeL : (ι → ℝ) →ₗ[ℝ] symT ι where
  toFun ξ := ⟨gaugeM k ξ, gaugeM_transpose k ξ⟩
  map_add' a b := Subtype.ext (by
    ext i j
    simp only [gaugeM, Submodule.coe_add, Matrix.add_apply, vecMulVec_apply, Pi.add_apply]; ring)
  map_smul' c a := Subtype.ext (by
    ext i j
    simp only [gaugeM, Submodule.coe_smul, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

theorem gaugeL_coe (ξ : ι → ℝ) : (gaugeL k ξ).1 = gaugeM k ξ := rfl

theorem coneMap_apply (H : symT ι) :
    coneMap M k H = H.1 *ᵥ (M *ᵥ k) - ((M * H.1).trace / 2) • k := rfl

theorem coneMap_surjective (hM : Mᵀ = M) (hdet : M.det ≠ 0) (hD : 3 ≤ Fintype.card ι)
    (hk : k ≠ 0) : Function.Surjective (coneMap M k) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  set c : ι → ℝ := fun i => f (Pi.single i 1) with hc
  have hfc : ∀ x, f x = c ⬝ᵥ x := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ f x, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm, hc]
    congr 2; funext j; simp [Pi.single_apply, eq_comm]
  have hz : ∀ H' : Matrix ι ι ℝ, H'ᵀ = H' →
      (H' * (gaugeM c (M *ᵥ k) - (c ⬝ᵥ k) • M)).trace = 0 := by
    intro H' hH'
    have h1 : f (coneMap M k ⟨H', hH'⟩) = 0 := hf (LinearMap.mem_range_self _ _)
    rw [hfc] at h1
    simp only [coneMap, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at h1
    rw [Matrix.mul_sub, trace_sub, gaugeM, Matrix.mul_add, trace_add, trace_mul_vmv, trace_mul_vmv,
      dot_sym H' hH' (M *ᵥ k) c, Matrix.mul_smul, trace_smul, smul_eq_mul, trace_mul_comm H' M]
    linarith
  have hsym : (gaugeM c (M *ᵥ k) - (c ⬝ᵥ k) • M)ᵀ = gaugeM c (M *ᵥ k) - (c ⬝ᵥ k) • M := by
    rw [transpose_sub, gaugeM_transpose, transpose_smul, hM]
  have h0 := sub_eq_zero.mp (sym_trace_zero hsym hz)
  have hs := gauge_rank hdet hD _ _ _ h0
  rw [hs, zero_smul] at h0
  have hcomm : gaugeM (M *ᵥ k) c = 0 := by rw [← h0, gaugeM, gaugeM, add_comm]
  have hc0 := gauge_zero (mulVec_ne hdet hk) hcomm
  exact hf0 (LinearMap.ext fun x => by rw [hfc, hc0, zero_dotProduct]; rfl)

theorem gaugeL_injective (hk : k ≠ 0) : Function.Injective (gaugeL k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ξ h
  exact gauge_zero hk (congrArg Subtype.val h)

/-- On the cone the relabellings lie in the radical. -/
theorem gauge_le_cone (hM : Mᵀ = M) (hn : k2 M k = 0) :
    LinearMap.range (gaugeL k) ≤ LinearMap.ker (coneMap M k) := by
  rintro _ ⟨ξ, rfl⟩
  rw [LinearMap.mem_ker]
  have h1 : k ⬝ᵥ (M *ᵥ k) = 0 := hn
  have htr : (M * gaugeM k ξ).trace = 2 * (ξ ⬝ᵥ (M *ᵥ k)) := by
    rw [gaugeM, Matrix.mul_add, trace_add, trace_mul_vmv, trace_mul_vmv, dot_sym M hM k ξ]; ring
  rw [coneMap_apply, gaugeL_coe, gauge_mulVec, h1, htr, zero_smul, add_zero]
  rw [mul_div_cancel_left₀ _ two_ne_zero, sub_self]

variable (M k) in
/-- The radical on the cone, as symmetric tensors: `H = Hᵀ`, `H(Mk) = ½ tr(MH) k`. -/
def coneRad : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {H | Hᵀ = H ∧ H *ᵥ (M *ᵥ k) = ((M * H).trace / 2) • k}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by rw [transpose_add, ha, hb], by
      rw [add_mulVec, ha', hb', Matrix.mul_add, trace_add, add_div, add_smul]⟩
  zero_mem' := ⟨transpose_zero, by simp⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    exact ⟨by rw [transpose_smul, ha], by
      rw [smul_mulVec, ha', Matrix.mul_smul, trace_smul, smul_eq_mul, smul_smul, mul_div_assoc]⟩

variable (k) in
/-- The relabelling orbit `{k ⊙ ξ}`. -/
def orbit : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {H | ∃ ξ, H = gaugeM k ξ}
  add_mem' := by
    rintro _ _ ⟨ξ, rfl⟩ ⟨η, rfl⟩
    exact ⟨ξ + η, by ext i j; simp [gaugeM, vecMulVec_apply]; ring⟩
  zero_mem' := ⟨0, by ext i j; simp [gaugeM, vecMulVec_apply]⟩
  smul_mem' := by
    rintro c _ ⟨ξ, rfl⟩
    exact ⟨c • ξ, by ext i j; simp [gaugeM, vecMulVec_apply]; ring⟩

theorem coneRad_eq : coneRad M k = (LinearMap.ker (coneMap M k)).map (symT ι).subtype := by
  ext H
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨H, h1⟩, by rw [coneMap_apply]; exact sub_eq_zero.mpr h2, rfl⟩
  · rintro ⟨H', h, rfl⟩
    rw [coneMap_apply] at h
    exact ⟨H'.2, sub_eq_zero.mp h⟩

theorem orbit_eq : orbit k = (LinearMap.range (gaugeL k)).map (symT ι).subtype := by
  ext H
  simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.subtype_apply]
  constructor
  · rintro ⟨ξ, rfl⟩; exact ⟨_, ⟨ξ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨ξ, rfl⟩, rfl⟩; exact ⟨ξ, rfl⟩

theorem orbit_le (hM : Mᵀ = M) (hn : k2 M k = 0) : orbit k ≤ coneRad M k := by
  rw [orbit_eq, coneRad_eq]; exact Submodule.map_mono (gauge_le_cone hM hn)

/-- **Theorem «Physical quotient»: the dimension of the radical modulo relabellings on the cone.**
`dim(orbit) = D`, `dim(rad) + D = dim Sym²`, and the quotient has dimension `dim Sym² − 2D`. -/
theorem physical_quotient_dim (hM : Mᵀ = M) (hdet : M.det ≠ 0) (hD : 3 ≤ Fintype.card ι)
    (hk : k ≠ 0) (hn : k2 M k = 0) :
    finrank ℝ (orbit k) = Fintype.card ι ∧
      finrank ℝ (coneRad M k) + Fintype.card ι = finrank ℝ (symT ι) ∧
      finrank ℝ (coneRad M k ⧸ (orbit k).submoduleOf (coneRad M k)) + 2 * Fintype.card ι =
        finrank ℝ (symT ι) := by
  have hinj : Function.Injective (symT ι).subtype := Subtype.val_injective
  have h1 : finrank ℝ (orbit k) = Fintype.card ι := by
    rw [orbit_eq, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq,
      LinearMap.finrank_range_of_inj (gaugeL_injective hk), finrank_fintype_fun_eq_card]
  have h2 : finrank ℝ (coneRad M k) + Fintype.card ι = finrank ℝ (symT ι) := by
    have := LinearMap.finrank_range_add_finrank_ker (coneMap M k)
    rw [LinearMap.range_eq_top.mpr (coneMap_surjective hM hdet hD hk), finrank_top,
      finrank_fintype_fun_eq_card] at this
    rw [coneRad_eq, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq]
    omega
  refine ⟨h1, h2, ?_⟩
  have h3 := Submodule.finrank_quotient_add_finrank ((orbit k).submoduleOf (coneRad M k))
  rw [(Submodule.submoduleOfEquivOfLe (orbit_le hM hn)).finrank_eq, h1] at h3
  omega

omit [DecidableEq ι] in
/-- `dim Sym²(ℝ^D) = D(D+1)/2`. -/
theorem finrank_symT : finrank ℝ (symT ι) = (Fintype.card ι + 1).choose 2 := by
  let e : symT ι ≃ₗ[ℝ] (Sym2 ι → ℝ) :=
    { toFun := fun M z => Sym2.lift ⟨fun i j => M.1 i j, fun i j => by
        have := congrFun (congrFun M.2 i) j; simpa [Matrix.transpose_apply] using this.symm⟩ z
      invFun := fun f => ⟨Matrix.of fun i j => f s(i, j), by
        ext i j; rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, Sym2.eq_swap]⟩
      map_add' := fun M N => by funext z; induction z using Sym2.ind; simp
      map_smul' := fun c M => by funext z; induction z using Sym2.ind; simp
      left_inv := fun M => by ext i j; simp
      right_inv := fun f => by funext z; induction z using Sym2.ind; simp }
  rw [e.finrank_eq, finrank_fintype_fun_eq_card, Sym2.card]

/-- **`D = 4`: radical of dimension six, orbit of dimension four, two polarizations.** -/
theorem physical_quotient_four (hM : Mᵀ = M) (hdet : M.det ≠ 0) (hD : Fintype.card ι = 4)
    (hk : k ≠ 0) (hn : k2 M k = 0) :
    finrank ℝ (symT ι) = 10 ∧ finrank ℝ (coneRad M k) = 6 ∧ finrank ℝ (orbit k) = 4 ∧
      finrank ℝ (coneRad M k ⧸ (orbit k).submoduleOf (coneRad M k)) = 2 := by
  obtain ⟨h1, h2, h3⟩ := physical_quotient_dim hM hdet (by omega) hk hn
  have h4 : finrank ℝ (symT ι) = 10 := by rw [finrank_symT, hD]; decide
  rw [h4] at h2 h3
  omega

end QEG.PaperI.Radical
