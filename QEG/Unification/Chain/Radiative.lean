module

public import QEG.Unification.Chain.NullFrame
public import QEG.Unification.Chain.EinsteinMaxwell
public import QEG.Unification.SymmetricBlock

/-!
# The radiative content of the carrier (Theorem 4.3)

**Starting points**: `einstein_maxwell` (`EinsteinMaxwell`), the symbol of the metric response `u · Fierz–Pauli`, `u ≠ 0`, of Paper I
(`tensor_pole_master`), and `null_frame` (`NullFrame`).

* `phase_quadratic`: in the selected density the connection enters by its square; there is no second variation mixing metric and phase.
* `phSym`: the phase symbol, the value of `z f_{μν}f^{μν}` on a plane wave (`fSq_wave`).
* `radiative_content`: at every nonzero null covector `k` of the carrier, the kernel of the joint symbol, modulo relabellings `kξ + ξk` and changes of
  the phase origin `λk`, is carried isomorphically onto `Sym²₀(ℝ²) × ℝ²`, of dimension `2 + 2`; the rotations about the ray act on the first factor with
  weight two and on the second with weight one, and no nonzero map between the two commutes with them.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix Module QEG.TT QEG.FPGeneral QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Density QEG.PaperII QEG.Unification.Joint

/-! ### The phase symbol -/

section phase
variable {ι : Type*} [Fintype ι]

/-- **The phase symbol**: the value of `z f_{μν} f^{μν}` at `f = k ∧ a`. -/
noncomputable def phSym (z : ℝ) (M : Matrix ι ι ℝ) (k a : ι → ℝ) : ℝ :=
  z * ∑ μ, ∑ ν, ∑ α, ∑ β, M μ α * M ν β * ((k μ * a ν - k ν * a μ) * (k α * a β - k β * a α))

theorem phSym_eq (z : ℝ) {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (k a : ι → ℝ) :
    phSym z M k a = 2 * z * (k2 M k * k2 M a - (k ⬝ᵥ M *ᵥ a) ^ 2) := by
  have h : ∀ x y : ι → ℝ, x ⬝ᵥ M *ᵥ y = ∑ μ, ∑ α, M μ α * (x μ * y α) := fun x y => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hc : a ⬝ᵥ M *ᵥ k = k ⬝ᵥ M *ᵥ a := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  have p : ∀ x y x' y' : ι → ℝ, ∑ μ, ∑ ν, ∑ α, ∑ β, M μ α * M ν β * ((x μ * x' ν) * (y α * y' β)) = (x ⬝ᵥ M *ᵥ y) * (x' ⬝ᵥ M *ᵥ y') := by
    intro x y x' y'
    rw [h, h, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e : ∀ μ ν α β, M μ α * M ν β * ((k μ * a ν - k ν * a μ) * (k α * a β - k β * a α)) =
      M μ α * M ν β * ((k μ * a ν) * (k α * a β)) - M μ α * M ν β * ((k μ * a ν) * (a α * k β)) -
        M μ α * M ν β * ((a μ * k ν) * (k α * a β)) + M μ α * M ν β * ((a μ * k ν) * (a α * k β)) := fun _ _ _ _ => by ring
  unfold phSym k2
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, p, hc]
  ring

end phase

/-- **The phase symbol is read on plane waves**: on the flat comparison the density of the connection `a_ν sin(k·x)` is `cos²(k·x)` times it. -/
theorem fSq_wave (g : M4) (k a : Fin 4 → ℝ) (z : ℝ) (x : Fin 4 → ℝ) :
    z * fSq (fun _ => g) (fun ν y => a ν * Real.sin (k ⬝ᵥ y)) x = Real.cos (k ⬝ᵥ x) ^ 2 * phSym z g⁻¹ k a := by
  have hd : ∀ (c : ℝ) (μ : Fin 4), fderiv ℝ (fun y : Fin 4 → ℝ => c * Real.sin (k ⬝ᵥ y)) x (Pi.single μ 1) = c * (Real.cos (k ⬝ᵥ x) * k μ) := by
    intro c μ
    have h1 : HasFDerivAt (fun y : Fin 4 → ℝ => k ⬝ᵥ y) (∑ i, k i • (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ)) x := by
      simp only [dotProduct]
      exact HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i x).const_mul (k i)
    have h2 := (h1.sin.const_mul c).fderiv
    rw [h2]
    simp [Pi.single_apply]
  have hc : ∀ μ ν, curv (fun ν y => a ν * Real.sin (k ⬝ᵥ y)) μ ν x = Real.cos (k ⬝ᵥ x) * (k μ * a ν - k ν * a μ) := by
    intro μ ν
    show fderiv ℝ (fun y => a ν * Real.sin (k ⬝ᵥ y)) x (Pi.single μ 1) - fderiv ℝ (fun y => a μ * Real.sin (k ⬝ᵥ y)) x (Pi.single ν 1) = _
    rw [hd, hd]; ring
  unfold fSq phSym
  simp only [hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ### The kernel in the null frame -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the symmetric tensors -/
def SymIx (ι : Type*) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {H | Hᵀ = H}
  add_mem' := fun {a b} ha hb => by show (a + b)ᵀ = _; rw [transpose_add, ha, hb]
  zero_mem' := transpose_zero
  smul_mem' := fun c a ha => by show (c • a)ᵀ = _; rw [transpose_smul, ha]

/-- the joint configurations at one momentum -/
abbrev Conf (ι : Type*) := SymIx ι × (ι → ℝ)

/-- the second variation of a quadratic symbol -/
def polar {V : Type*} [Add V] (Q : V → ℝ) (x y : V) : ℝ := Q (x + y) - Q x - Q y

/-- the tensors in the null frame -/
def toFrame {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ} (F : NullFrame M k σ) : Conf ι ≃ₗ[ℝ] SymT × (Idx 2 → ℝ) where
  toFun x := (⟨fun μ ν => (F.Pᵀ * x.1.1 * F.P) μ ν, fun μ ν => by
    have : (F.Pᵀ * x.1.1 * F.P)ᵀ = F.Pᵀ * x.1.1 * F.P := by
      rw [transpose_mul, transpose_mul, transpose_transpose, show x.1.1ᵀ = x.1.1 from x.1.2, Matrix.mul_assoc]
    exact congrFun (congrFun this ν) μ⟩, F.Pᵀ *ᵥ x.2)
  invFun y := (⟨F.Qᵀ * Matrix.of y.1.1 * F.Q, by
    show (F.Qᵀ * Matrix.of y.1.1 * F.Q)ᵀ = _
    have : (Matrix.of y.1.1)ᵀ = Matrix.of y.1.1 := by ext a b; exact y.1.2 b a
    rw [transpose_mul, transpose_mul, transpose_transpose, this, Matrix.mul_assoc]⟩, F.Qᵀ *ᵥ y.2)
  map_add' x y := by
    refine Prod.ext (Subtype.ext ?_) (mulVec_add _ _ _)
    funext μ ν
    show (F.Pᵀ * (x.1.1 + y.1.1) * F.P) μ ν = _
    rw [Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' c x := by
    refine Prod.ext (Subtype.ext ?_) (mulVec_smul _ _ _)
    funext μ ν
    show (F.Pᵀ * (c • x.1.1) * F.P) μ ν = _
    rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
  left_inv x := by
    have h1 : F.Qᵀ * F.Pᵀ = 1 := by rw [← transpose_mul, F.PQ, transpose_one]
    refine Prod.ext (Subtype.ext ?_) ?_
    · show F.Qᵀ * (F.Pᵀ * x.1.1 * F.P) * F.Q = x.1.1
      calc _ = (F.Qᵀ * F.Pᵀ) * x.1.1 * (F.P * F.Q) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, F.PQ, Matrix.one_mul, Matrix.mul_one]
    · show F.Qᵀ *ᵥ (F.Pᵀ *ᵥ x.2) = x.2
      rw [mulVec_mulVec, h1, one_mulVec]
  right_inv y := by
    have h1 : F.Pᵀ * F.Qᵀ = 1 := by rw [← transpose_mul, F.QP, transpose_one]
    refine Prod.ext (Subtype.ext ?_) ?_
    · have : F.Pᵀ * (F.Qᵀ * Matrix.of y.1.1 * F.Q) * F.P = Matrix.of y.1.1 := by
        calc _ = (F.Pᵀ * F.Qᵀ) * Matrix.of y.1.1 * (F.Q * F.P) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [h1, F.QP, Matrix.one_mul, Matrix.mul_one]
      exact this
    · show F.Pᵀ *ᵥ (F.Qᵀ *ᵥ y.2) = y.2
      rw [mulVec_mulVec, h1, one_mulVec]

/-- **The joint symbol at the momentum `k`**: Fierz–Pauli with the modulus `u` and the phase with the modulus `z`. -/
noncomputable def jointSym (u z : ℝ) (M : Matrix ι ι ℝ) (k : ι → ℝ) (x : Conf ι) : ℝ :=
  u * Lgen (M := M) ![-1, 2, -2, 1] k x.1.1 + phSym z M k x.2

/-- the relabellings and the changes of the phase origin -/
def Origins (k : ι → ℝ) : Submodule ℝ (Conf ι) where
  carrier := {x | (∃ ξ, x.1.1 = gaugeM k ξ) ∧ ∃ c : ℝ, x.2 = c • k}
  add_mem' := by
    rintro x y ⟨⟨ξ, h1⟩, c, h2⟩ ⟨⟨η, h3⟩, d, h4⟩
    refine ⟨⟨ξ + η, ?_⟩, c + d, ?_⟩
    · show x.1.1 + y.1.1 = _
      rw [h1, h3]; ext i j; simp [gaugeM, vecMulVec_apply]; ring
    · show x.2 + y.2 = _
      rw [h2, h4, add_smul]
  zero_mem' := ⟨⟨0, by ext i j; simp [gaugeM]⟩, 0, by simp⟩
  smul_mem' := by
    rintro r x ⟨⟨ξ, h1⟩, c, h2⟩
    refine ⟨⟨r • ξ, ?_⟩, r * c, ?_⟩
    · show r • x.1.1 = _
      rw [h1]; ext i j; simp [gaugeM, vecMulVec_apply]; ring
    · show r • x.2 = _
      rw [h2, smul_smul]

/-- the transverse part, on the configurations -/
def transv {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ} (F : NullFrame M k σ) : Conf ι →ₗ[ℝ] (Fin 2 → Fin 2 → ℝ) × (Fin 2 → ℝ) where
  toFun x := (fun A B => (toFrame F x).1.1 (.inr A) (.inr B), fun A => (toFrame F x).2 (.inr A))
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

theorem kl_dot (y : Idx 2 → ℝ) : (kl 1 : Idx 2 → ℝ) ⬝ᵥ Gm 2 *ᵥ y = y (.inl 1) := by
  simp [dotProduct, mulVec, Gm, G, kl, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- **The second variation of the joint symbol in the null frame.** -/
theorem polar_joint {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ} (hM : Mᵀ = M) (F : NullFrame M k σ) (u z : ℝ) (x y : Conf ι) :
    polar (jointSym u z M k) x y = u * σ ^ 3 * pol 1 (toFrame F x).1.1 (toFrame F y).1.1 -
      4 * z * σ ^ 2 * ((toFrame F x).2 (.inl 1) * (toFrame F y).2 (.inl 1)) := by
  have key : ∀ x : Conf ι, jointSym u z M k x = u * (σ ^ 3 * LFP 1 (toFrame F x).1.1) - 2 * z * σ ^ 2 * (toFrame F x).2 (.inl 1) ^ 2 := by
    intro x
    have h0 : k2 M k = 0 := by
      rw [k2, dot_frame F, F.ray, kl_dot]; simp [kl]
    have h1 : k ⬝ᵥ M *ᵥ x.2 = σ * (toFrame F x).2 (.inl 1) := by
      rw [dot_frame F, F.ray, kl_dot]; rfl
    unfold jointSym
    rw [phSym_eq z hM, h0, h1, lgen_frame F, ← lgen_eq_LFP 1 _ (toFrame F x).1.2]
    show u * (σ ^ 3 * Lgen (M := Gm 2) ![-1, 2, -2, 1] (kl 1) (F.Pᵀ * x.1.1 * F.P)) + _ = _
    have : Matrix.of (toFrame F x).1.1 = F.Pᵀ * x.1.1 * F.P := rfl
    rw [this]; ring
  unfold polar
  rw [key, key, key, map_add]
  have h2 : ((toFrame F x + toFrame F y).1.1 : Idx 2 → Idx 2 → ℝ) = fun μ ν => (toFrame F x).1.1 μ ν + (toFrame F y).1.1 μ ν := rfl
  have h3 : (toFrame F x + toFrame F y).2 (.inl 1) = (toFrame F x).2 (.inl 1) + (toFrame F y).2 (.inl 1) := rfl
  rw [h2, h3]
  unfold pol
  ring

/-- the kernel of the joint symbol, read in the null frame -/
theorem ker_joint {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ} (hM : Mᵀ = M) (F : NullFrame M k σ) (hσ : σ ≠ 0) {u z : ℝ} (hu : u ≠ 0) (hz : z ≠ 0) (x : Conf ι) :
    (∀ y, polar (jointSym u z M k) x y = 0) ↔ (toFrame F x).1 ∈ KerFPs ∧ (toFrame F x).2 (.inl 1) = 0 := by
  constructor
  · intro h
    have h1 : ∀ w : SymT × (Idx 2 → ℝ), u * σ ^ 3 * pol 1 (toFrame F x).1.1 w.1.1 - 4 * z * σ ^ 2 * ((toFrame F x).2 (.inl 1) * w.2 (.inl 1)) = 0 := fun w => by
      have := h ((toFrame F).symm w)
      rwa [polar_joint hM F, LinearEquiv.apply_symm_apply] at this
    constructor
    · refine ⟨(toFrame F x).1.2, (stationary_iff_euler (by norm_num) 1 one_ne_zero _ (toFrame F x).1.2).1 fun δ hδ => ?_⟩
      have h2 := h1 (⟨δ, hδ⟩, 0)
      simp only [Pi.zero_apply, mul_zero, sub_zero] at h2
      exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero hu (pow_ne_zero 3 hσ))
    · have h2 := h1 (0, fun _ => 1)
      have h3 : pol 1 (toFrame F x).1.1 ((0 : SymT) : Idx 2 → Idx 2 → ℝ) = 0 := by
        rw [pol_formula 1 _ _ (toFrame F x).1.2 (0 : SymT).2]; simp
      rw [h3, mul_zero, zero_sub, neg_eq_zero, mul_one] at h2
      exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero (mul_ne_zero four_ne_zero hz) (pow_ne_zero 2 hσ))
  · rintro ⟨h1, h2⟩ y
    rw [polar_joint hM F, h2, (stationary_iff_euler (by norm_num) 1 one_ne_zero _ (toFrame F x).1.2).2 h1.2 _ (toFrame F y).1.2]
    ring

/-- the kernel as a subspace -/
def RadK {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ} (F : NullFrame M k σ) : Submodule ℝ (Conf ι) where
  carrier := {x | (toFrame F x).1 ∈ KerFPs ∧ (toFrame F x).2 (.inl 1) = 0}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · rw [map_add]; exact add_mem h1 h3
    · rw [map_add]; show _ + _ = (0 : ℝ); rw [h2, h4, add_zero]
  zero_mem' := by rw [Set.mem_ofPred_eq, map_zero]; exact ⟨zero_mem _, rfl⟩
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [map_smul]; exact Submodule.smul_mem _ _ h1
    · rw [map_smul]; show _ * _ = (0 : ℝ); rw [h2, mul_zero]

/-- the transverse part of a radiative configuration -/
def radT {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ} (F : NullFrame M k σ) : RadK F →ₗ[ℝ] sym0 × (Fin 2 → ℝ) where
  toFun x := (⟨fun A B => (toFrame F x.1).1.1 (.inr A) (.inr B), by
    rw [← Sym0n_two]; exact tPart_mem (by norm_num) one_ne_zero ⟨(toFrame F x.1).1.1, x.2.1⟩⟩, fun A => (toFrame F x.1).2 (.inr A))
  map_add' x y := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext A B; show (toFrame F (x.1 + y.1)).1.1 _ _ = _; rw [map_add]; rfl
    · funext A; show (toFrame F (x.1 + y.1)).2 _ = _; rw [map_add]; rfl
  map_smul' c x := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext A B; show (toFrame F (c • x.1)).1.1 _ _ = _; rw [map_smul]; rfl
    · funext A; show (toFrame F (c • x.1)).2 _ = _; rw [map_smul]; rfl

theorem radT_surj {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ} (F : NullFrame M k σ) : Function.Surjective (radT F) := by
  rintro ⟨s, v⟩
  obtain ⟨h, hh⟩ := tPart_surj (n := 2) (by norm_num) (one_ne_zero : (1 : ℝ) ≠ 0) s.1 (by rw [Sym0n_two]; exact s.2)
  let w : SymT × (Idx 2 → ℝ) := (⟨h.1, h.2.1⟩, Sum.elim 0 v)
  refine ⟨⟨(toFrame F).symm w, ?_⟩, ?_⟩
  · show (toFrame F ((toFrame F).symm w)).1 ∈ KerFPs ∧ (toFrame F ((toFrame F).symm w)).2 (.inl 1) = 0
    rw [LinearEquiv.apply_symm_apply]
    exact ⟨h.2, rfl⟩
  · refine Prod.ext (Subtype.ext ?_) ?_
    · funext A B
      show (toFrame F ((toFrame F).symm w)).1.1 _ _ = _
      rw [LinearEquiv.apply_symm_apply]; exact congrFun (congrFun hh A) B
    · funext A
      show (toFrame F ((toFrame F).symm w)).2 _ = _
      rw [LinearEquiv.apply_symm_apply]; rfl

theorem gauge_frame {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ} (F : NullFrame M k σ) (ξ : ι → ℝ) :
    F.Pᵀ * gaugeM k ξ * F.P = Matrix.of (TT.gauge 1 (F.Pᵀ *ᵥ ξ)) := by
  have h : ∀ x y : ι → ℝ, F.Pᵀ * vecMulVec x y * F.P = vecMulVec (F.Pᵀ *ᵥ x) (F.Pᵀ *ᵥ y) := fun x y => by
    rw [mul_vecMulVec, vecMulVec_mul, mulVec_transpose F.P y]
  rw [gaugeM, Matrix.mul_add, Matrix.add_mul, h, h, F.ray]
  ext a b
  simp only [Matrix.add_apply, vecMulVec_apply, Matrix.of_apply, TT.gauge]; ring

theorem radT_ker {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ} (F : NullFrame M k σ) :
    LinearMap.ker (radT F) = (Origins k).submoduleOf (RadK F) := by
  have hQP : F.Qᵀ * F.Pᵀ = 1 := by rw [← transpose_mul, F.PQ, transpose_one]
  have hPQ : F.Pᵀ * F.Qᵀ = 1 := by rw [← transpose_mul, F.QP, transpose_one]
  have hk : F.Qᵀ *ᵥ kl 1 = k := by rw [← F.ray, mulVec_mulVec, hQP, one_mulVec]
  ext x
  show radT F x = 0 ↔ (∃ ξ, x.1.1.1 = gaugeM k ξ) ∧ ∃ c : ℝ, x.1.2 = c • k
  constructor
  · intro h
    have h1 : tPart 1 (⟨(toFrame F x.1).1.1, x.2.1⟩ : KerFP (n := 2) 1) = 0 := congrArg (fun p => p.1.1) h
    have h2 : ∀ A, (toFrame F x.1).2 (.inr A) = 0 := fun A => congrFun (congrArg Prod.snd h) A
    have h3 : (⟨(toFrame F x.1).1.1, x.2.1⟩ : KerFP (n := 2) 1) ∈ GaugeFP 1 := by
      rw [← tPart_ker (by norm_num) one_ne_zero]; exact h1
    obtain ⟨η, hη⟩ := h3
    refine ⟨⟨F.Qᵀ *ᵥ η, ?_⟩, (toFrame F x.1).2 (.inl 0), ?_⟩
    · have h4 : F.Pᵀ * x.1.1.1 * F.P = F.Pᵀ * gaugeM k (F.Qᵀ *ᵥ η) * F.P := by
        rw [gauge_frame, mulVec_mulVec, hPQ, one_mulVec]
        ext a b
        exact (congrFun (congrFun (congrArg Subtype.val hη) a) b).symm
      have c : ∀ H : Matrix ι ι ℝ, F.Qᵀ * (F.Pᵀ * H * F.P) * F.Q = H := fun H => by
        calc _ = (F.Qᵀ * F.Pᵀ) * H * (F.P * F.Q) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hQP, F.PQ, Matrix.one_mul, Matrix.mul_one]
      rw [← c x.1.1.1, h4, c]
    · have h5 : (toFrame F x.1).2 = (toFrame F x.1).2 (.inl 0) • kl 1 := by
        funext μ
        rcases μ with a | A
        · fin_cases a
          · simp [kl]
          · simpa [kl] using x.2.2
        · simpa [kl] using h2 A
      have h6 : x.1.2 = F.Qᵀ *ᵥ (toFrame F x.1).2 := by
        show _ = F.Qᵀ *ᵥ (F.Pᵀ *ᵥ x.1.2); rw [mulVec_mulVec, hQP, one_mulVec]
      rw [h6, h5, mulVec_smul, hk]; simp [kl]
  · rintro ⟨⟨ξ, h1⟩, c, h2⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext A B
      show (F.Pᵀ * x.1.1.1 * F.P) (.inr A) (.inr B) = 0
      rw [h1, gauge_frame]; simp [TT.gauge, kl]
    · funext A
      show (F.Pᵀ *ᵥ x.1.2) (.inr A) = 0
      rw [h2, mulVec_smul, F.ray]; simp [kl]

/-- the rotation about the ray, in the null frame -/
noncomputable def rayR (θ : ℝ) : Matrix (Idx 2) (Idx 2) ℝ := Matrix.fromBlocks 1 0 0 (Matrix.of (rotM θ))

theorem rayR_metric (θ : ℝ) : (rayR θ)ᵀ * Gm 2 * rayR θ = Gm 2 := by
  have hc := Real.sin_sq_add_cos_sq θ
  ext i j
  rcases i with a | A <;> rcases j with b | B <;>
    simp [Matrix.mul_apply, Gm, G, rayR, rotM, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]
  · fin_cases A <;> fin_cases B <;> simp <;> nlinarith [hc]

theorem rayR_ray (θ : ℝ) : rayR θ *ᵥ kl 1 = kl 1 := by
  funext i
  rcases i with a | A
  · fin_cases a <;> simp [mulVec, dotProduct, rayR, kl, Fintype.sum_sum_type, Fin.sum_univ_two]
  · simp [mulVec, dotProduct, rayR, kl, Fintype.sum_sum_type]

/-- **The rotation of the carrier about the ray `k`.** -/
noncomputable def rayRot {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ} (F : NullFrame M k σ) (θ : ℝ) : Matrix ι ι ℝ := F.P * (rayR θ)ᵀ * F.Q

theorem rayRot_metric {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ} (F : NullFrame M k σ) (θ : ℝ) : rayRot F θ * M * (rayRot F θ)ᵀ = M := by
  have h : ∀ N, N = σ • (F.P * Gm 2 * F.Pᵀ) → rayRot F θ * N * (rayRot F θ)ᵀ = σ • (F.P * Gm 2 * F.Pᵀ) := by
    rintro N rfl
    have hPQ : F.Pᵀ * F.Qᵀ = 1 := by rw [← transpose_mul, F.QP, transpose_one]
    calc _ = σ • (F.P * (rayR θ)ᵀ * (F.Q * F.P) * Gm 2 * (F.Pᵀ * F.Qᵀ) * rayR θ * F.Pᵀ) := by
          simp only [rayRot, transpose_mul, transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = σ • (F.P * ((rayR θ)ᵀ * Gm 2 * rayR θ) * F.Pᵀ) := by
          rw [F.QP, hPQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [rayR_metric]
  rw [h M F.metric, ← F.metric]

theorem rayRot_ray {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ} (F : NullFrame M k σ) (θ : ℝ) : (rayRot F θ)ᵀ *ᵥ k = k := by
  have hQP : F.Qᵀ * F.Pᵀ = 1 := by rw [← transpose_mul, F.PQ, transpose_one]
  rw [rayRot, transpose_mul, transpose_mul, transpose_transpose, ← mulVec_mulVec, ← mulVec_mulVec, F.ray, rayR_ray, ← F.ray, mulVec_mulVec, hQP, one_mulVec]

/-- a change of frame of the carrier on the configurations -/
def act (L : Matrix ι ι ℝ) (x : Conf ι) : Conf ι := (⟨Lᵀ * x.1.1 * L, by
  show (Lᵀ * x.1.1 * L)ᵀ = _
  rw [transpose_mul, transpose_mul, transpose_transpose, show x.1.1ᵀ = x.1.1 from x.1.2, Matrix.mul_assoc]⟩, Lᵀ *ᵥ x.2)

theorem act_frame {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ} (F : NullFrame M k σ) (θ : ℝ) (x : Conf ι) :
    (Matrix.of (toFrame F (act (rayRot F θ) x)).1.1 = rayR θ * Matrix.of (toFrame F x).1.1 * (rayR θ)ᵀ) ∧
      (toFrame F (act (rayRot F θ) x)).2 = rayR θ *ᵥ (toFrame F x).2 := by
  have hPQ : F.Pᵀ * F.Qᵀ = 1 := by rw [← transpose_mul, F.QP, transpose_one]
  constructor
  · show F.Pᵀ * ((rayRot F θ)ᵀ * x.1.1 * rayRot F θ) * F.P = rayR θ * (F.Pᵀ * x.1.1 * F.P) * (rayR θ)ᵀ
    calc _ = (F.Pᵀ * F.Qᵀ) * rayR θ * F.Pᵀ * x.1.1 * F.P * (rayR θ)ᵀ * (F.Q * F.P) := by
          simp only [rayRot, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = _ := by rw [hPQ, F.QP]; simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  · show F.Pᵀ *ᵥ ((rayRot F θ)ᵀ *ᵥ x.2) = rayR θ *ᵥ (F.Pᵀ *ᵥ x.2)
    simp only [mulVec_mulVec]
    congr 1
    calc F.Pᵀ * (rayRot F θ)ᵀ = (F.Pᵀ * F.Qᵀ) * rayR θ * F.Pᵀ := by simp only [rayRot, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = _ := by rw [hPQ, Matrix.one_mul]

/-- the components of the rotated tensor -/
theorem rayR_conj (θ : ℝ) (X : Idx 2 → Idx 2 → ℝ) :
    (rayR θ * Matrix.of X * (rayR θ)ᵀ) (.inl 1) (.inl 1) = X (.inl 1) (.inl 1) ∧
      (∀ A, (rayR θ * Matrix.of X * (rayR θ)ᵀ) (.inl 1) (.inr A) = ∑ B, rotM θ A B * X (.inl 1) (.inr B)) ∧
      ∀ A B, (rayR θ * Matrix.of X * (rayR θ)ᵀ) (.inr A) (.inr B) = rotT θ (fun C D => X (.inr C) (.inr D)) A B := by
  refine ⟨?_, fun A => ?_, fun A B => ?_⟩
  · simp [Matrix.mul_apply, rayR, Fintype.sum_sum_type, Matrix.one_apply]
  · simp [Matrix.mul_apply, rayR, Fintype.sum_sum_type, Matrix.one_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.mul_apply, rayR, Fintype.sum_sum_type, Fin.sum_univ_two, rotT]; ring

theorem act_mem {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ} (F : NullFrame M k σ) (θ : ℝ) {x : Conf ι} (hx : x ∈ RadK F) : act (rayRot F θ) x ∈ RadK F := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  obtain ⟨e1, e2⟩ := act_frame F θ x
  obtain ⟨c1, c2, c3⟩ := (euler_kernel_iff (by norm_num) 1 one_ne_zero _ h1).1 h2
  have e3 : ∀ μ ν, (toFrame F (act (rayRot F θ) x)).1.1 μ ν = (rayR θ * Matrix.of (toFrame F x).1.1 * (rayR θ)ᵀ) μ ν := fun μ ν => congrFun (congrFun e1 μ) ν
  obtain ⟨r1, r2, r3⟩ := rayR_conj θ (toFrame F x).1.1
  refine ⟨⟨(toFrame F (act (rayRot F θ) x)).1.2, (euler_kernel_iff (by norm_num) 1 one_ne_zero _ (toFrame F (act (rayRot F θ) x)).1.2).2 ⟨?_, fun A => ?_, ?_⟩⟩, ?_⟩
  · show (toFrame F (act (rayRot F θ) x)).1.1 _ _ = 0
    rw [e3, r1]; exact c1
  · show (toFrame F (act (rayRot F θ) x)).1.1 _ _ = 0
    rw [e3, r2]
    exact Finset.sum_eq_zero fun B _ => by rw [show (toFrame F x).1.1 (.inl 1) (.inr B) = 0 from c2 B, mul_zero]
  · show ∑ A, (toFrame F (act (rayRot F θ) x)).1.1 (.inr A) (.inr A) = 0
    simp only [e3, r3]
    have hs : (fun C D => (toFrame F x).1.1 (.inr C) (.inr D)) ∈ sym0 := ⟨h1 _ _, by simpa [Fin.sum_univ_two] using c3⟩
    simpa [Fin.sum_univ_two] using (rotT_mem θ hs).2
  · rw [e2]
    have h4 : (rayR θ *ᵥ (toFrame F x).2) (.inl 1) = (toFrame F x).2 (.inl 1) := by
      simp [mulVec, dotProduct, rayR, Fintype.sum_sum_type, Matrix.one_apply]
    rw [h4]; exact h3

/-- **The rotation about the ray acts on the transverse parts with the matrices `R s Rᵀ` and `R v`.** -/
theorem radT_act {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ} (F : NullFrame M k σ) (θ : ℝ) (x : RadK F) :
    radT F ⟨act (rayRot F θ) x.1, act_mem F θ x.2⟩ = (rotS θ (radT F x).1, rotV θ (radT F x).2) := by
  obtain ⟨e1, e2⟩ := act_frame F θ x.1
  refine Prod.ext (Subtype.ext ?_) ?_
  · funext A B
    exact (congrFun (congrFun e1 (.inr A)) (.inr B)).trans ((rayR_conj θ (toFrame F x.1).1.1).2.2 A B)
  · funext A
    show (toFrame F (act (rayRot F θ) x.1)).2 (.inr A) = _
    rw [e2]
    show (rayR θ *ᵥ (toFrame F x.1).2) (.inr A) = ∑ c, rotM θ A c * (toFrame F x.1).2 (.inr c)
    simp [mulVec, dotProduct, rayR, Fintype.sum_sum_type]

/-! ### The carrier -/

theorem lgen_reindex {n : ℕ} (e : Idx n ≃ Fin 4) (N : Matrix (Idx n) (Idx n) ℝ) (a : Fin 4 → ℝ) (k : Fin 4 → ℝ) (H : M4) :
    Lgen (M := N) a (fun i => k (e i)) (H.submatrix e e) = Lgen (M := N.submatrix e.symm e.symm) a k H := by
  have hN : N = (N.submatrix e.symm e.symm).submatrix e e := by ext i j; simp
  generalize N.submatrix e.symm e.symm = N' at hN
  subst hN
  have h1 : ∀ (A : M4) (x : Fin 4 → ℝ), (A.submatrix e e) *ᵥ (fun i => x (e i)) = fun i => (A *ᵥ x) (e i) := fun A x => by
    funext i; simp only [mulVec, dotProduct, submatrix_apply]
    exact Equiv.sum_comp e fun j => A (e i) j * x j
  have h2 : ∀ x y : Fin 4 → ℝ, (fun i => x (e i)) ⬝ᵥ (fun i => y (e i)) = x ⬝ᵥ y := fun x y => Equiv.sum_comp e fun j => x j * y j
  have h3 : ∀ A : M4, trace (A.submatrix e e) = trace A := fun A => Equiv.sum_comp e fun j => A j j
  unfold Lgen I1 I2 I3 I4 k2
  simp only [submatrix_mul_equiv, h1, h2, h3]

/-- the coefficients of `z f f` are read with the inverse of the flat comparison -/
theorem flatG_inv {n : ℕ} {M : CarrierModel} (R : FlatRealization M n) (e : Idx n ≃ Fin 4) : (flatG R e)⁻¹ = R.G⁻¹.submatrix e.symm e.symm :=
  inv_submatrix_equiv R.G e.symm e.symm

/-- **The connection enters the selected density by its square**: no second variation mixes the metric and the phase. -/
theorem phase_quadratic (G : (Fin 4 → ℝ) → M4) (a : Fin 4 → (Fin 4 → ℝ) → ℝ) (ha : ∀ ν, Differentiable ℝ (a ν)) (z θ r : ℝ) (x : Fin 4 → ℝ) :
    z * fSq G (r • a) x * Real.sqrt |(G x).det| + θ * fDual (r • a) x = r ^ 2 * (z * fSq G a x * Real.sqrt |(G x).det| + θ * fDual a x) := by
  have hc : ∀ μ ν, curv (r • a) μ ν x = r * curv a μ ν x := fun μ ν => by
    show fderiv ℝ (r • a ν) x (Pi.single μ 1) - fderiv ℝ (r • a μ) x (Pi.single ν 1) = r * (fderiv ℝ (a ν) x (Pi.single μ 1) - fderiv ℝ (a μ) x (Pi.single ν 1))
    rw [fderiv_const_smul (ha ν x), fderiv_const_smul (ha μ x)]
    simp only [_root_.smul_apply, smul_eq_mul]; ring
  have h1 : fSq G (r • a) x = r ^ 2 * fSq G a x := by
    unfold fSq
    simp only [hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : fDual (r • a) x = r ^ 2 * fDual a x := by
    unfold fDual
    simp only [hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2]; ring

/-- **The joint symbol of the carrier**: the quadratic density of the joint action, `√|G|` included, on the wave `x sin(k·X)`. The metric part is the symbol of the response `R.K` over `8π²`: that symbol is the second variation
at the wave `e^{2πik·X}`, twice the density at the momentum `2πk` (`carrierSym_strain`, on the transverse traceless polarizations and up to a total divergence, and `carrierSym_phase` in `CarrierFlux` compare the two parts with the density itself). -/
noncomputable def carrierSym {n : ℕ} {M : CarrierModel} (R : FlatRealization M n) (e : Idx n ≃ Fin 4)
    (cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ) (z : ℝ) (k : Fin 4 → ℝ) (x : Conf (Fin 4)) : ℝ :=
  symbolQ (c6 cd) (fun i => k (e i)) (x.1.1.submatrix e e) / (8 * Real.pi ^ 2) + phSym (Real.sqrt |(flatG R e).det| * z) (flatG R e)⁻¹ k x.2

/-- **Theorem 4.3, the radiative content of the carrier.** -/
theorem radiative_content {n : ℕ} {hODE : PaperI.Cited.ConstantCoefficientDimension} {M : CarrierModel} (R : HistoryRealization hODE M n)
    (e : Idx n ≃ Fin 4) (hSF : PaperI.Cited.SchurFrobenius) (hFFT : PaperI.Cited.FFTOrthogonalSymbols)
    (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) {z : ℝ} (hz : z ≠ 0) :
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ, densitySym cd = R.K ∧
      ∀ k : Fin 4 → ℝ, k ≠ 0 → k2 (flatG R.toFlatRealization e)⁻¹ k = 0 →
        ∃ (K : Submodule ℝ (Conf (Fin 4))) (T : K →ₗ[ℝ] sym0 × (Fin 2 → ℝ)) (L : ℝ → M4) (hL : ∀ θ, ∀ x ∈ K, act (L θ) x ∈ K),
          (∀ x, x ∈ K ↔ ∀ y : Conf (Fin 4), polar (carrierSym R.toFlatRealization e cd z k) x y = 0) ∧
          Function.Surjective T ∧ (∀ x : K, T x = 0 ↔ x.1 ∈ Origins k) ∧
          finrank ℝ (K ⧸ (Origins k).submoduleOf K) = 4 ∧
          (∀ θ, L θ * (flatG R.toFlatRealization e)⁻¹ * (L θ)ᵀ = (flatG R.toFlatRealization e)⁻¹ ∧ (L θ)ᵀ *ᵥ k = k) ∧
          ∀ (θ : ℝ) (x : K), T ⟨act (L θ) x.1, hL θ x.1 x.2⟩ = (rotS θ (T x).1, rotV θ (T x).2) := by
  obtain ⟨s, hs, hflat⟩ := exists_sheet R hSF hFFT hU e
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hs0 : -s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  obtain ⟨cd, hcd, u, hu, hsym, -⟩ := R.toPrimitiveRealization.tensor_pole_master hFFT hU
  refine ⟨cd, hcd, fun k hk hk0 => ?_⟩
  obtain ⟨F⟩ := null_frame hs2 hflat k hk hk0
  have hMs : ((flatG R.toFlatRealization e)⁻¹)ᵀ = (flatG R.toFlatRealization e)⁻¹ := by rw [transpose_nonsing_inv, hflat.symm]
  have hD : Real.sqrt |(flatG R.toFlatRealization e).det| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 (hflat.det_ne hs2))).ne'
  have hu' : u / (8 * Real.pi ^ 2) ≠ 0 := div_ne_zero hu (by positivity)
  have hz' : Real.sqrt |(flatG R.toFlatRealization e).det| * z ≠ 0 := mul_ne_zero hD hz
  have hQ : carrierSym R.toFlatRealization e cd z k = jointSym (u / (8 * Real.pi ^ 2)) (Real.sqrt |(flatG R.toFlatRealization e).det| * z) (flatG R.toFlatRealization e)⁻¹ k := by
    funext x
    unfold carrierSym jointSym
    rw [hsym _ _ (by rw [transpose_submatrix, show x.1.1ᵀ = x.1.1 from x.1.2]), lgen_reindex, flatG_inv]; ring
  refine ⟨RadK F, radT F, rayRot F, fun θ x hx => act_mem F θ hx, fun x => ?_, radT_surj F, fun x => ?_, ?_,
    fun θ => ⟨rayRot_metric F θ, rayRot_ray F θ⟩, radT_act F⟩
  · rw [hQ]; exact (ker_joint hMs F hs0 hu' hz' x).symm
  · exact (Submodule.ext_iff.1 (radT_ker F) x)
  · rw [← radT_ker F, ((radT F).quotKerEquivOfSurjective (radT_surj F)).finrank_eq, finrank_prod, finrank_sym0]
    simp

/-- **No map between the two readings commutes with the rotations about the ray**: neither radiative field is a function of the other. -/
theorem readings_independent :
    (∀ L : sym0 →ₗ[ℝ] (Fin 2 → ℝ), (∀ θ s, L (rotS θ s) = rotV θ (L s)) → L = 0) ∧
      ∀ L : (Fin 2 → ℝ) →ₗ[ℝ] sym0, (∀ θ v, L (rotV θ v) = rotS θ (L v)) → L = 0 :=
  ⟨no_equivariant_strain_vector, no_equivariant_vector_strain⟩

end QEG.Unification.Chain
