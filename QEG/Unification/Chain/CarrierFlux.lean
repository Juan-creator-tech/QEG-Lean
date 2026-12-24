module

public import QEG.Unification.Chain.Calibration

/-!
# The symplectic form of the carrier at a null momentum (Theorem 6.1 (iv))

**Starting points**: the joint symbol of the carrier (`carrierSym`, `radiative_content` in `Radiative`), which is the quadratic density of the joint action on waves (`carrierSym_strain`, `carrierSym_phase`), and `modulus`.

* `fluxOf`: the derivative of the polarized symbol along the conormal `m`; nothing is read or assumed about it. That minus half of it is the mean current of the
  quadratic action between two waves of one momentum is `current_mean` for a general quadratic density; the momenta of the joint action are not written out.
* `flux_joint`: its value on the radiative configurations, for any symbol of the joint form.
* `carrier_form`: for the joint action with the constants `c`, `z` it is `−√|G| (k·m) (c ⟨T₂x, T₂y⟩ + 8 s z ⟨T₁x, T₁y⟩)`, with `T₂`, `T₁` the transverse parts of the strain and of the connection; by the calibration of the two
  static blocks `8 s z = c ℓ²`, `ℓ` the unit of the phase (`weights_one`): one form, with one coefficient.
* `carrier_form_properties`: it does not see relabellings nor changes of phase origin, it is invariant under the rotations about the ray, it is the sum of its restrictions to the two sectors, and for `k·m ≠ 0` its only null
  directions are the relabellings and the changes of origin.
* `carrierOmega`: the symplectic form of the waves of a finite family of momenta, the sum of the forms at each momentum; that it is the mean current of the family, the waves of different momenta leaving no trace, is `carrierOmega_mean` (`WaveOrthogonality`).
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix Module QEG.TT QEG.FPGeneral QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Density QEG.PaperII QEG.Unification.Joint

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the value at `t = 0` of the derivative of a polynomial of degree two -/
theorem deriv_quad (a b c : ℝ) : deriv (fun t : ℝ => a + t * b + t ^ 2 * c) 0 = b := by
  have h : HasDerivAt (fun t : ℝ => a + t * b + t ^ 2 * c) (1 * b + 2 * (0 : ℝ) ^ 1 * c) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).add (((hasDerivAt_pow 2 (0 : ℝ))).mul_const c)
  rw [h.deriv]; simp

/-- **The general quadratic symbol in the null frame**, at every covector. -/
theorem lgen_frame_all {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ} (F : NullFrame M k σ) (a : Fin 4 → ℝ) (p : ι → ℝ) (H : Matrix ι ι ℝ) :
    Lgen (M := M) a p H = σ ^ 3 * Lgen (M := Gm 2) a (F.Pᵀ *ᵥ p) (F.Pᵀ * H * F.P) := by
  have e1 : ∀ x y : ι → ℝ, x ⬝ᵥ M *ᵥ y = σ * ((F.Pᵀ *ᵥ x) ⬝ᵥ Gm 2 *ᵥ (F.Pᵀ *ᵥ y)) := dot_frame F
  have eM : ∀ y : ι → ℝ, M *ᵥ y = σ • (F.P *ᵥ (Gm 2 *ᵥ (F.Pᵀ *ᵥ y))) := fun y => by
    conv_lhs => rw [F.metric]
    rw [smul_mulVec, mulVec_mulVec, mulVec_mulVec]
  have hk2 : k2 M p = σ * k2 (Gm 2) ((F.Pᵀ *ᵥ p)) := by rw [k2, e1]; rfl
  have hv : F.Pᵀ *ᵥ (H *ᵥ (M *ᵥ p)) = σ • ((F.Pᵀ * H * F.P) *ᵥ (Gm 2 *ᵥ (F.Pᵀ *ᵥ p))) := by
    rw [eM, mulVec_smul, mulVec_smul]; simp only [mulVec_mulVec, Matrix.mul_assoc]
  have h2 : I2 M p H = σ ^ 3 * I2 (Gm 2) ((F.Pᵀ *ᵥ p)) (F.Pᵀ * H * F.P) := by
    unfold I2
    rw [e1, hv, mulVec_smul, smul_dotProduct, dotProduct_smul]; simp only [smul_eq_mul]; ring
  have h1 : trace (M * H * M * H) = σ ^ 2 * trace (Gm 2 * (F.Pᵀ * H * F.P) * Gm 2 * (F.Pᵀ * H * F.P)) := by
    have : M * H * M * H = M * (H * M * H) := by simp only [Matrix.mul_assoc]
    have h : F.Pᵀ * (H * M * H) * F.P = σ • ((F.Pᵀ * H * F.P) * Gm 2 * (F.Pᵀ * H * F.P)) := by
      have : ∀ N, N = σ • (F.P * Gm 2 * F.Pᵀ) → F.Pᵀ * (H * N * H) * F.P = σ • ((F.Pᵀ * H * F.P) * Gm 2 * (F.Pᵀ * H * F.P)) := by
        rintro N rfl
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      exact this M F.metric
    rw [this, tr_frame F, h, Matrix.mul_smul, trace_smul, smul_eq_mul]
    simp only [Matrix.mul_assoc]; ring
  have h3 : (M *ᵥ p) ⬝ᵥ (H *ᵥ (M *ᵥ p)) = σ ^ 2 * ((Gm 2 *ᵥ (F.Pᵀ *ᵥ p)) ⬝ᵥ ((F.Pᵀ * H * F.P) *ᵥ (Gm 2 *ᵥ (F.Pᵀ *ᵥ p)))) := by
    rw [eM, smul_dotProduct, mulVec_smul, dotProduct_smul, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    simp only [smul_eq_mul, mulVec_mulVec, Matrix.mul_assoc]; ring
  unfold Lgen
  rw [h2]
  unfold I1 I3 I4
  rw [hk2, h1, h3, tr_frame F]
  ring

omit [DecidableEq ι] in
/-- the polarized quadratic symbol -/
theorem polar_lgen {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (p : ι → ℝ) (X Y : Matrix ι ι ℝ) :
    polar (fun H : Matrix ι ι ℝ => Lgen (M := M) ![-1, 2, -2, 1] p H) X Y = -2 * k2 M p * trace (M * X * M * Y) + 4 * ((X *ᵥ (M *ᵥ p)) ⬝ᵥ (M *ᵥ (Y *ᵥ (M *ᵥ p)))) -
      2 * (((M *ᵥ p) ⬝ᵥ (X *ᵥ (M *ᵥ p))) * trace (M * Y) + ((M *ᵥ p) ⬝ᵥ (Y *ᵥ (M *ᵥ p))) * trace (M * X)) + 2 * k2 M p * (trace (M * X) * trace (M * Y)) := by
  have e1 : trace (M * Y * M * X) = trace (M * X * M * Y) := by rw [Matrix.mul_assoc (M * Y), trace_mul_comm, ← Matrix.mul_assoc]
  have e2 : (Y *ᵥ (M *ᵥ p)) ⬝ᵥ (M *ᵥ (X *ᵥ (M *ᵥ p))) = (X *ᵥ (M *ᵥ p)) ⬝ᵥ (M *ᵥ (Y *ᵥ (M *ᵥ p))) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  unfold polar Lgen I1 I2 I3 I4
  simp only [Matrix.mul_add, Matrix.add_mul, trace_add, Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add, add_dotProduct, e1, e2]
  simp
  ring

/-- the Fierz–Pauli part, on the kernel in the null frame -/
theorem flux_strain (m : Idx 2 → ℝ) (X Y : Idx 2 → Idx 2 → ℝ) (hX : Symm X) (hY : Symm Y)
    (x1 : X (.inl 1) (.inl 1) = 0) (x2 : ∀ A, X (.inl 1) (.inr A) = 0) (x3 : X (.inr 0) (.inr 0) + X (.inr 1) (.inr 1) = 0)
    (y1 : Y (.inl 1) (.inl 1) = 0) (y2 : ∀ A, Y (.inl 1) (.inr A) = 0) (y3 : Y (.inr 0) (.inr 0) + Y (.inr 1) (.inr 1) = 0) :
    ∃ c, ∀ t : ℝ, polar (fun H : Matrix (Idx 2) (Idx 2) ℝ => Lgen (M := Gm 2) ![-1, 2, -2, 1] (kl 1 + t • m) H) (Matrix.of X) (Matrix.of Y) =
      t * (-4 * m (.inl 1) * ∑ A, ∑ B, X (.inr A) (.inr B) * Y (.inr A) (.inr B)) + t ^ 2 * c := by
  have a1 : ∀ A, X (.inr A) (.inl 1) = 0 := fun A => (hX _ _).trans (x2 A)
  have b1 : ∀ A, Y (.inr A) (.inl 1) = 0 := fun A => (hY _ _).trans (y2 A)
  have a3 := hX (.inl 1) (.inl 0)
  have b3 := hY (.inl 1) (.inl 0)
  have a5 : X (.inr 1) (.inr 1) = -X (.inr 0) (.inr 0) := by linarith
  have b5 : Y (.inr 1) (.inr 1) = -Y (.inr 0) (.inr 0) := by linarith
  have a4 := hX (.inr 1) (.inr 0)
  have b4 := hY (.inr 1) (.inr 0)
  have t1 : trace (Gm 2 * Matrix.of X) = 2 * X (.inl 0) (.inl 1) := by
    simp [Gm, G, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, a3, a5]; ring
  have t2 : trace (Gm 2 * Matrix.of Y) = 2 * Y (.inl 0) (.inl 1) := by
    simp [Gm, G, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, b3, b5]; ring
  have gx : ∀ (Z : Idx 2 → Idx 2 → ℝ) μ ν, (Gm 2 * Matrix.of Z) μ ν = Z (match μ with | .inl 0 => .inl 1 | .inl 1 => .inl 0 | .inr A => .inr A) ν := by
    intro Z μ ν
    rcases μ with a | A
    · fin_cases a <;> simp [Gm, G, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    · simp [Gm, G, Matrix.mul_apply, Fintype.sum_sum_type]
  have t3 : trace (Gm 2 * Matrix.of X * Gm 2 * Matrix.of Y) = 2 * (X (.inl 0) (.inl 1) * Y (.inl 0) (.inl 1)) + ∑ A, ∑ B, X (.inr A) (.inr B) * Y (.inr A) (.inr B) := by
    rw [Matrix.mul_assoc (Gm 2 * Matrix.of X)]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := Gm 2 * Matrix.of X), gx, Fintype.sum_sum_type, Fin.sum_univ_two, x1, x2, y1, y2, a1, b1, a3, b3, a4, b4]
    ring
  have gv : ∀ p : Idx 2 → ℝ, Gm 2 *ᵥ p = fun μ => p (match μ with | .inl 0 => .inl 1 | .inl 1 => .inl 0 | .inr A => .inr A) := by
    intro p; funext μ
    rcases μ with a | A
    · fin_cases a <;> simp [Gm, G, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    · simp [Gm, G, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  -- the values on the ray
  have r : ∀ (Z : Idx 2 → Idx 2 → ℝ), Z (.inl 1) (.inl 1) = 0 → (∀ A, Z (.inr A) (.inl 1) = 0) → (Matrix.of Z) *ᵥ (Gm 2 *ᵥ kl 1) = Z (.inl 0) (.inl 1) • kl 1 := by
    intro Z z1 z2; funext μ
    rw [gv]
    rcases μ with a | A
    · fin_cases a <;> simp [Matrix.mulVec, dotProduct, kl, Fintype.sum_sum_type, Fin.sum_univ_two, z1]
    · simp [Matrix.mulVec, dotProduct, kl, Fintype.sum_sum_type, Fin.sum_univ_two, z2]
  have hk : (kl 1 : Idx 2 → ℝ) ⬝ᵥ (Gm 2 *ᵥ kl 1) = 0 := by rw [kl_dot]; simp [kl]
  have hsm : ∀ x y : Idx 2 → ℝ, x ⬝ᵥ (Gm 2 *ᵥ y) = y ⬝ᵥ (Gm 2 *ᵥ x) := fun x y => by rw [dotProduct_mulVec, ← mulVec_transpose, FPGeneral.Gm_symm, dotProduct_comm]
  have hsZ : ∀ (Z : Idx 2 → Idx 2 → ℝ), Symm Z → ∀ x y : Idx 2 → ℝ, x ⬝ᵥ ((Matrix.of Z) *ᵥ y) = y ⬝ᵥ ((Matrix.of Z) *ᵥ x) := fun Z hZ x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, show (Matrix.of Z)ᵀ = Matrix.of Z from by ext a b; exact hZ b a, dotProduct_comm]
  have hv : ∀ x : Idx 2 → ℝ, (Gm 2 *ᵥ x) ⬝ᵥ kl 1 = x (.inl 1) := fun x => by rw [dotProduct_comm, kl_dot]
  have hkm : k2 (Gm 2) m = m ⬝ᵥ (Gm 2 *ᵥ m) := rfl
  set ξ := X (.inl 0) (.inl 1)
  set η := Y (.inl 0) (.inl 1)
  set S := ∑ A, ∑ B, X (.inr A) (.inr B) * Y (.inr A) (.inr B)
  have rX := r X x1 a1
  have rY := r Y y1 b1
  refine ⟨-2 * k2 (Gm 2) m * (2 * (ξ * η) + S) + 4 * ((Matrix.of X *ᵥ (Gm 2 *ᵥ m)) ⬝ᵥ (Gm 2 *ᵥ (Matrix.of Y *ᵥ (Gm 2 *ᵥ m)))) -
      2 * (((Gm 2 *ᵥ m) ⬝ᵥ (Matrix.of X *ᵥ (Gm 2 *ᵥ m))) * (2 * η) + ((Gm 2 *ᵥ m) ⬝ᵥ (Matrix.of Y *ᵥ (Gm 2 *ᵥ m))) * (2 * ξ)) + 2 * k2 (Gm 2) m * (2 * ξ * (2 * η)), fun t => ?_⟩
  rw [polar_lgen FPGeneral.Gm_symm, t1, t2, t3]
  have k1 : k2 (Gm 2) (kl 1 + t • m) = 2 * t * m (.inl 1) + t ^ 2 * k2 (Gm 2) m := by
    rw [hkm]; unfold k2
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hk, hsm m (kl 1), kl_dot]; ring
  have q : ∀ (Z : Idx 2 → Idx 2 → ℝ) ζ, Symm Z → (Matrix.of Z) *ᵥ (Gm 2 *ᵥ kl 1) = ζ • kl 1 →
      (Gm 2 *ᵥ (kl 1 + t • m)) ⬝ᵥ (Matrix.of Z *ᵥ (Gm 2 *ᵥ (kl 1 + t • m))) = 2 * t * (ζ * m (.inl 1)) + t ^ 2 * ((Gm 2 *ᵥ m) ⬝ᵥ (Matrix.of Z *ᵥ (Gm 2 *ᵥ m))) := by
    intro Z ζ hZ hr
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsZ Z hZ (Gm 2 *ᵥ kl 1) (Gm 2 *ᵥ m), hr, hv]
    simp [kl]; ring
  have w : (Matrix.of X *ᵥ (Gm 2 *ᵥ (kl 1 + t • m))) ⬝ᵥ (Gm 2 *ᵥ (Matrix.of Y *ᵥ (Gm 2 *ᵥ (kl 1 + t • m)))) =
      2 * t * (ξ * η * m (.inl 1)) + t ^ 2 * ((Matrix.of X *ᵥ (Gm 2 *ᵥ m)) ⬝ᵥ (Gm 2 *ᵥ (Matrix.of Y *ᵥ (Gm 2 *ᵥ m)))) := by
    have h1 : ∀ (Z : Idx 2 → Idx 2 → ℝ) ζ, Symm Z → (Matrix.of Z) *ᵥ (Gm 2 *ᵥ kl 1) = ζ • kl 1 → (kl 1 : Idx 2 → ℝ) ⬝ᵥ (Gm 2 *ᵥ (Matrix.of Z *ᵥ (Gm 2 *ᵥ m))) = ζ * m (.inl 1) := by
      intro Z ζ hZ hr
      rw [dotProduct_mulVec, ← mulVec_transpose, FPGeneral.Gm_symm, hsZ Z hZ, hr, dotProduct_smul, smul_eq_mul, hv]
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, rX, rY, hk, h1 Y η hY rY, hsm (Matrix.of X *ᵥ (Gm 2 *ᵥ m)) (kl 1), h1 X ξ hX rX]
    ring
  rw [k1, q X ξ hX rX, q Y η hY rY, w]
  ring

omit [DecidableEq ι] in
/-- the phase part, on the connections with `k·a = 0` -/
theorem flux_phase {M : Matrix ι ι ℝ} (hM : Mᵀ = M) {k : ι → ℝ} (h0 : k2 M k = 0) (z : ℝ) (n a b : ι → ℝ) (ha : k ⬝ᵥ M *ᵥ a = 0) (hb : k ⬝ᵥ M *ᵥ b = 0) :
    ∃ c, ∀ t : ℝ, polar (fun a => phSym z M (k + t • n) a) a b = t * (8 * z * (k ⬝ᵥ M *ᵥ n) * (a ⬝ᵥ M *ᵥ b)) + t ^ 2 * c := by
  have hs : ∀ x y : ι → ℝ, x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := fun x y => by rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  refine ⟨4 * z * (k2 M n * (a ⬝ᵥ M *ᵥ b) - (n ⬝ᵥ M *ᵥ a) * (n ⬝ᵥ M *ᵥ b)), fun t => ?_⟩
  unfold k2 at h0
  unfold polar
  simp only [phSym_eq z hM]
  unfold k2
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, h0, ha, hb, hs n k, hs b a]
  ring

/-- **The form of a quadratic action between two waves of momentum `k`**, through a hypersurface of conormal `n`: the derivative along `n` of the polarized symbol `Q`. -/
noncomputable def fluxOf (Q : (ι → ℝ) → Conf ι → ℝ) (k n : ι → ℝ) (x y : Conf ι) : ℝ := deriv (fun t : ℝ => polar (Q (k + t • n)) x y) 0

/-- **The form of the joint symbol on the radiative configurations.** -/
theorem flux_joint {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ} (hM : Mᵀ = M) (F : NullFrame M k σ) (u z : ℝ) (n : ι → ℝ) (x y : RadK F) :
    fluxOf (jointSym u z M) k n x.1 y.1 = (k ⬝ᵥ M *ᵥ n) *
      (-4 * u * σ ^ 2 * ∑ A, ∑ B, (radT F x).1.1 A B * (radT F y).1.1 A B + 8 * z * σ * ∑ A, (radT F x).2 A * (radT F y).2 A) := by
  obtain ⟨⟨hx1, hx2⟩, hx3⟩ := x.2
  obtain ⟨⟨hy1, hy2⟩, hy3⟩ := y.2
  obtain ⟨a1, a2, a3⟩ := (euler_kernel_iff (by norm_num) 1 one_ne_zero _ hx1).1 hx2
  obtain ⟨b1, b2, b3⟩ := (euler_kernel_iff (by norm_num) 1 one_ne_zero _ hy1).1 hy2
  obtain ⟨c, hc⟩ := flux_strain (F.Pᵀ *ᵥ n) (toFrame F x.1).1.1 (toFrame F y.1).1.1 hx1 hy1 a1 a2 (by simpa [Fin.sum_univ_two] using a3) b1 b2 (by simpa [Fin.sum_univ_two] using b3)
  have hd : ∀ v : ι → ℝ, k ⬝ᵥ M *ᵥ v = σ * (F.Pᵀ *ᵥ v) (.inl 1) := fun v => by rw [dot_frame F, F.ray, kl_dot]
  have h0 : k2 M k = 0 := by rw [k2, hd, F.ray]; simp [kl]
  obtain ⟨d, hd'⟩ := flux_phase hM h0 z n x.1.2 y.1.2 (by rw [hd]; exact mul_eq_zero_of_right _ hx3) (by rw [hd]; exact mul_eq_zero_of_right _ hy3)
  have hab : x.1.2 ⬝ᵥ M *ᵥ y.1.2 = σ * ∑ A, (radT F x).2 A * (radT F y).2 A := by
    rw [dot_frame F]
    have h1 : (F.Pᵀ *ᵥ x.1.2) (.inl 1) = 0 := hx3
    have h2 : (F.Pᵀ *ᵥ y.1.2) (.inl 1) = 0 := hy3
    have h3 : (F.Pᵀ *ᵥ x.1.2) ⬝ᵥ Gm 2 *ᵥ (F.Pᵀ *ᵥ y.1.2) = ∑ A, (F.Pᵀ *ᵥ x.1.2) (.inr A) * (F.Pᵀ *ᵥ y.1.2) (.inr A) := by
      generalize F.Pᵀ *ᵥ x.1.2 = v at h1 ⊢
      generalize F.Pᵀ *ᵥ y.1.2 = w at h2 ⊢
      simp [dotProduct, mulVec, Gm, G, Fintype.sum_sum_type, Fin.sum_univ_two, h1, h2]
    rw [h3]; rfl
  have key : ∀ t : ℝ, polar (jointSym u z M (k + t • n)) x.1 y.1 = 0 + t * ((k ⬝ᵥ M *ᵥ n) *
      (-4 * u * σ ^ 2 * ∑ A, ∑ B, (radT F x).1.1 A B * (radT F y).1.1 A B + 8 * z * σ * ∑ A, (radT F x).2 A * (radT F y).2 A)) + t ^ 2 * (u * σ ^ 3 * c + d) := by
    intro t
    have e1 : polar (jointSym u z M (k + t • n)) x.1 y.1 = u * (σ ^ 3 * polar (fun H : Matrix (Idx 2) (Idx 2) ℝ => Lgen (M := Gm 2) ![-1, 2, -2, 1] (kl 1 + t • (F.Pᵀ *ᵥ n)) H)
        (Matrix.of (toFrame F x.1).1.1) (Matrix.of (toFrame F y.1).1.1)) + polar (fun a => phSym z M (k + t • n) a) x.1.2 y.1.2 := by
      have e2 : ∀ H, Lgen (M := M) ![-1, 2, -2, 1] (k + t • n) H = σ ^ 3 * Lgen (M := Gm 2) ![-1, 2, -2, 1] (kl 1 + t • (F.Pᵀ *ᵥ n)) (F.Pᵀ * H * F.P) := fun H => by
        rw [lgen_frame_all F, mulVec_add, mulVec_smul, F.ray]
      have e3 : ∀ w : Conf ι, F.Pᵀ * w.1.1 * F.P = Matrix.of (toFrame F w).1.1 := fun _ => rfl
      have e4 : F.Pᵀ * (x.1 + y.1).1.1 * F.P = Matrix.of (toFrame F x.1).1.1 + Matrix.of (toFrame F y.1).1.1 := by
        rw [← e3, ← e3, ← Matrix.add_mul, ← Matrix.mul_add]; rfl
      unfold polar jointSym
      simp only [e2, e4, e3]
      show _ + phSym z M (k + t • n) (x.1.2 + y.1.2) - _ - _ = _
      ring
    rw [e1, hc, hd', hab, hd n]
    show u * (σ ^ 3 * (t * (-4 * (F.Pᵀ *ᵥ n) (.inl 1) * ∑ A, ∑ B, (radT F x).1.1 A B * (radT F y).1.1 A B) + t ^ 2 * c)) + _ = _
    ring
  unfold fluxOf
  rw [funext key, deriv_quad]

/-! ### The form of the carrier -/

/-- the transverse parts of the strain and of the connection -/
abbrev Rad := sym0 × (Fin 2 → ℝ)

/-- **The form of the carrier on the transverse parts**, with the weights `c₂` of the strain and `c₁` of the connection. -/
def radForm (c₂ c₁ : ℝ) : LinearMap.BilinForm ℝ Rad := LinearMap.mk₂ ℝ (fun x y => c₂ * ∑ A, ∑ B, x.1.1 A B * y.1.1 A B + c₁ * ∑ A, x.2 A * y.2 A)
  (fun x x' y => by simp [Fin.sum_univ_two]; ring) (fun c x y => by simp [Fin.sum_univ_two]; ring) (fun x y y' => by simp [Fin.sum_univ_two]; ring) (fun c x y => by simp [Fin.sum_univ_two]; ring)

theorem radForm_apply (c₂ c₁ : ℝ) (x y : Rad) : radForm c₂ c₁ x y = c₂ * ∑ A, ∑ B, x.1.1 A B * y.1.1 A B + c₁ * ∑ A, x.2 A * y.2 A := rfl

theorem radForm_symm (c₂ c₁ : ℝ) (x y : Rad) : radForm c₂ c₁ x y = radForm c₂ c₁ y x := by
  simp only [radForm_apply, Fin.sum_univ_two]; ring

/-- it is the sum of its restrictions to the two sectors -/
theorem radForm_split (c₂ c₁ : ℝ) (x y : Rad) : radForm c₂ c₁ x y = radForm c₂ c₁ (x.1, 0) (y.1, 0) + radForm c₂ c₁ (0, x.2) (0, y.2) := by
  simp [radForm_apply]

/-- the rotations about the ray preserve it -/
theorem radForm_rot (c₂ c₁ θ : ℝ) (x y : Rad) : radForm c₂ c₁ (rotS θ x.1, rotV θ x.2) (rotS θ y.1, rotV θ y.2) = radForm c₂ c₁ x y := by
  have hc := Real.sin_sq_add_cos_sq θ
  obtain ⟨⟨s, s1, s2⟩, v⟩ := x
  obtain ⟨⟨t, t1, t2⟩, w⟩ := y
  have h1 : ∑ A, rotV θ v A * rotV θ w A = ∑ A, v A * w A := by
    simp [rotV, rotM, Fin.sum_univ_two]
    linear_combination (v 0 * w 0 + v 1 * w 1) * hc
  have h2 : ∑ A, ∑ B, rotT θ s A B * rotT θ t A B = ∑ A, ∑ B, s A B * t A B := by
    simp [rotT, rotM, Fin.sum_univ_two]
    linear_combination (s 0 0 * t 0 0 + s 0 1 * t 0 1 + s 1 0 * t 1 0 + s 1 1 * t 1 1) * (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1) * hc
  rw [radForm_apply, radForm_apply]
  exact congrArg₂ (· + ·) (congrArg (c₂ * ·) h2) (congrArg (c₁ * ·) h1)

/-- it is nondegenerate -/
theorem radForm_nondeg {c₂ c₁ : ℝ} (h₂ : c₂ ≠ 0) (h₁ : c₁ ≠ 0) {x : Rad} (h : ∀ y, radForm c₂ c₁ x y = 0) : x = 0 := by
  obtain ⟨⟨s, hs⟩, v⟩ := x
  have k1 := h (⟨s, hs⟩, 0)
  have k2 := h (0, v)
  simp only [radForm_apply, Fin.sum_univ_two] at k1 k2
  simp at k1 k2
  have k1' := k1.resolve_left h₂
  have k2' := k2.resolve_left h₁
  refine Prod.ext (Subtype.ext ?_) ?_
  · funext A B; fin_cases A <;> fin_cases B <;> simp <;> nlinarith [sq_nonneg (s 0 0), sq_nonneg (s 0 1), sq_nonneg (s 1 0), sq_nonneg (s 1 1)]
  · funext A; fin_cases A <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- **The metric part of the joint symbol is the density of the joint action**, on the transverse traceless polarizations: `Ld` is the quadratic density of `√|G| R` in the first derivatives, equal to it up to a total divergence, and `c` its coefficient. -/
theorem carrierSym_strain {n : ℕ} {hODE : PaperI.Cited.ConstantCoefficientDimension} {M : CarrierModel} {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (R : PrimitiveRealization hODE M n) (e : Idx n ≃ Fin 4)
    (J : JointCarrier 𝒲 R.toFlatRealization e) {s c z θ : ℝ} (hs : s ^ 2 = 1) (hflat : OnSheet s (flatG R.toFlatRealization e)) (h : Selected J.𝓛 s c z θ) (hFFT : PaperI.Cited.FFTOrthogonalSymbols)
    (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ, densitySym cd = R.K ∧ ∀ (k : Idx n → ℝ) (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      H *ᵥ (R.G⁻¹ *ᵥ k) = 0 → trace (R.G⁻¹ * H) = 0 → symbolQ (c6 cd) k H / (8 * Real.pi ^ 2) = c * EH.Ld R.G fun μ => k μ • H := by
  obtain ⟨cd, hcd, hsym⟩ := modulus h𝒲 R e J hs hflat h hFFT hU
  refine ⟨cd, hcd, fun k H hH h1 h2 => ?_⟩
  have hπ := Real.pi_ne_zero
  rw [hsym k H hH, Ld_tt R.G_symm k hH h1 h2, fp_on_TT _ _ _ h1 h2]; field_simp; ring

/-- **The phase part of the joint symbol is the density of the joint action** on the wave `a sin(k·X)`. -/
theorem carrierSym_phase {N : ℕ} {𝓛 : JPt N → ℝ} {s c z θ : ℝ} (h : Selected 𝓛 s c z θ) {g : M4} (hg : OnSheet s g) (k a : Fin 4 → ℝ) : phSym (Real.sqrt |g.det| * z) g⁻¹ k a = waveDens 𝓛 g k a := by
  rw [waveDens_eq h hg]; unfold phSym; ring

/-- **The form of the carrier at every null momentum** (Theorem 6.1 (iv)): on the radiative kernel of Theorem 4.3 the form that the joint action gives through the conormal `m` is
`−√|G| (k·m) (c ⟨T₂x, T₂y⟩ + 8 s z ⟨T₁x, T₁y⟩)`. -/
theorem carrier_form {n : ℕ} {hODE : PaperI.Cited.ConstantCoefficientDimension} {M : CarrierModel} {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (R : HistoryRealization hODE M n)
    (e : Idx n ≃ Fin 4) (J : JointCarrier 𝒲 R.toFlatRealization e) (hFFT : PaperI.Cited.FFTOrthogonalSymbols)
    (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) {s c z θ : ℝ} (hs2 : s ^ 2 = 1) (hflat : OnSheet s (flatG R.toFlatRealization e)) (hsel : Selected J.𝓛 s c z θ) (hc : c ≠ 0) (hz : z ≠ 0) :
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ, densitySym cd = R.K ∧
      ∀ k : Fin 4 → ℝ, k ≠ 0 → k2 (flatG R.toFlatRealization e)⁻¹ k = 0 →
        ∃ (K : Submodule ℝ (Conf (Fin 4))) (T : K →ₗ[ℝ] sym0 × (Fin 2 → ℝ)) (L : ℝ → M4) (hL : ∀ θ, ∀ x ∈ K, act (L θ) x ∈ K),
          (∀ x, x ∈ K ↔ ∀ y : Conf (Fin 4), polar (carrierSym R.toFlatRealization e cd z k) x y = 0) ∧
          Function.Surjective T ∧ (∀ x : K, T x = 0 ↔ x.1 ∈ Origins k) ∧
          finrank ℝ (K ⧸ (Origins k).submoduleOf K) = 4 ∧
          (∀ θ, L θ * (flatG R.toFlatRealization e)⁻¹ * (L θ)ᵀ = (flatG R.toFlatRealization e)⁻¹ ∧ (L θ)ᵀ *ᵥ k = k) ∧
          (∀ (θ : ℝ) (x : K), T ⟨act (L θ) x.1, hL θ x.1 x.2⟩ = (rotS θ (T x).1, rotV θ (T x).2)) ∧
          ∀ (m : Fin 4 → ℝ) (x y : K), fluxOf (carrierSym R.toFlatRealization e cd z) k m x.1 y.1 =
            -(Real.sqrt |(flatG R.toFlatRealization e).det| * (k ⬝ᵥ (flatG R.toFlatRealization e)⁻¹ *ᵥ m)) * radForm c (8 * s * z) (T x) (T y) := by
  have hs0 : -s ≠ 0 := by rintro h; rw [neg_eq_zero] at h; subst h; norm_num at hs2
  have hD : Real.sqrt |(flatG R.toFlatRealization e).det| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 (hflat.det_ne hs2))).ne'
  have hπ := Real.pi_ne_zero
  have hdet : R.G.det = (flatG R.toFlatRealization e).det := (det_submatrix_equiv_self e.symm R.G).symm
  obtain ⟨cd, hcd, hsym⟩ := modulus h𝒲 R.toPrimitiveRealization e J hs2 hflat hsel hFFT hU
  refine ⟨cd, hcd, fun k hk hk0 => ?_⟩
  obtain ⟨F⟩ := null_frame hs2 hflat k hk hk0
  have hMs : ((flatG R.toFlatRealization e)⁻¹)ᵀ = (flatG R.toFlatRealization e)⁻¹ := by rw [transpose_nonsing_inv, hflat.symm]
  set S := Real.sqrt |(flatG R.toFlatRealization e).det| with hS
  have hu' : S * c / 4 ≠ 0 := div_ne_zero (mul_ne_zero hD hc) four_ne_zero
  have hz' : S * z ≠ 0 := mul_ne_zero hD hz
  have hQ : carrierSym R.toFlatRealization e cd z = jointSym (S * c / 4) (S * z) (flatG R.toFlatRealization e)⁻¹ := by
    funext k x
    unfold carrierSym jointSym
    rw [hsym _ _ (by rw [transpose_submatrix, show x.1.1ᵀ = x.1.1 from x.1.2]), lgen_reindex, flatG_inv, hdet]
    rw [← hS]; field_simp; ring
  refine ⟨RadK F, radT F, rayRot F, fun θ x hx => act_mem F θ hx, fun x => ?_, radT_surj F, fun x => ?_, ?_,
    fun θ => ⟨rayRot_metric F θ, rayRot_ray F θ⟩, radT_act F, fun m x y => ?_⟩
  · rw [hQ]; exact (ker_joint hMs F hs0 hu' hz' x).symm
  · exact (Submodule.ext_iff.1 (radT_ker F) x)
  · rw [← radT_ker F, ((radT F).quotKerEquivOfSurjective (radT_surj F)).finrank_eq, finrank_prod, finrank_sym0]
    simp
  · rw [hQ, flux_joint hMs F, radForm_apply, neg_sq, hs2]; ring

/-- **One coefficient for the two sectors**: with the calibration of the static blocks, `−s c ℓ² = 2(−4z)`, the weight of the phase is that of the strain times the square of the unit `ℓ` of the phase. -/
theorem weights_one {s c z ell : ℝ} (hs : s ^ 2 = 1) (h : -s * c * ell ^ 2 = 2 * (-4 * z)) (x y : Rad) : radForm c (8 * s * z) x y = c * radForm 1 (ell ^ 2) x y := by
  have e : 8 * s * z = c * ell ^ 2 := by linear_combination s * h + c * ell ^ 2 * hs
  rw [radForm_apply, radForm_apply, e]; ring

/-- **What the form does and does not see**: from the formula of `carrier_form`, it does not see relabellings nor changes of phase origin, the rotations about the ray preserve it, no strain pairs with a phase polarization, it
is the sum of its restrictions to the two sectors, and for `k·m ≠ 0` its null directions are the relabellings and the changes of origin. -/
theorem carrier_form_properties {k : Fin 4 → ℝ} {K : Submodule ℝ (Conf (Fin 4))} {T : K →ₗ[ℝ] Rad} {L : ℝ → M4} {hL : ∀ θ, ∀ x ∈ K, act (L θ) x ∈ K} (hT : Function.Surjective T)
    (hT0 : ∀ x : K, T x = 0 ↔ x.1 ∈ Origins k) (hrot : ∀ (θ : ℝ) (x : K), T ⟨act (L θ) x.1, hL θ x.1 x.2⟩ = (rotS θ (T x).1, rotV θ (T x).2)) {c₂ c₁ w : ℝ} (h₂ : c₂ ≠ 0) (h₁ : c₁ ≠ 0)
    {ω : Conf (Fin 4) → Conf (Fin 4) → ℝ} (hω : ∀ x y : K, ω x.1 y.1 = w * radForm c₂ c₁ (T x) (T y)) :
    (∀ x x' y : K, x.1 - x'.1 ∈ Origins k → ω x.1 y.1 = ω x'.1 y.1) ∧ (∀ x y : K, ω x.1 y.1 = ω y.1 x.1) ∧ (∀ θ, ∀ x y : K, ω (act (L θ) x.1) (act (L θ) y.1) = ω x.1 y.1) ∧
      (∀ x y : K, (T x).2 = 0 → (T y).1 = 0 → ω x.1 y.1 = 0) ∧
      (∀ x₂ x₁ y₂ y₁ : K, (T x₂).2 = 0 → (T x₁).1 = 0 → (T y₂).2 = 0 → (T y₁).1 = 0 → ω (x₂ + x₁).1 (y₂ + y₁).1 = ω x₂.1 y₂.1 + ω x₁.1 y₁.1) ∧
      (w ≠ 0 → ∀ x : K, (∀ y : K, ω x.1 y.1 = 0) → x.1 ∈ Origins k) := by
  have key : ∀ x y : K, (T x).2 = 0 → (T y).1 = 0 → ω x.1 y.1 = 0 := fun x y hx hy => by rw [hω, radForm_apply, hx, hy]; simp
  have hsym : ∀ x y : K, ω x.1 y.1 = ω y.1 x.1 := fun x y => by rw [hω, hω, radForm_symm]
  refine ⟨fun x x' y h => ?_, hsym, fun θ x y => ?_, key, fun x₂ x₁ y₂ y₁ a1 a2 a3 a4 => ?_, fun hw x h => ?_⟩
  · have : T x = T x' := by rw [← sub_eq_zero, ← map_sub]; exact (hT0 (x - x')).2 h
    rw [hω, hω, this]
  · have := hω ⟨act (L θ) x.1, hL θ x.1 x.2⟩ ⟨act (L θ) y.1, hL θ y.1 y.2⟩
    rw [hrot, hrot, radForm_rot, ← hω] at this
    exact this
  · have b1 := key x₂ y₁ a1 a4
    have b2 := (hsym x₁ y₂).trans (key y₂ x₁ a3 a2)
    rw [hω] at b1 b2
    rw [hω, map_add, map_add, hω, hω]
    simp only [map_add, LinearMap.add_apply]
    linear_combination b1 + b2
  · refine (hT0 x).1 (radForm_nondeg h₂ h₁ fun y => ?_)
    obtain ⟨y', rfl⟩ := hT y
    have := h y'
    rw [hω] at this
    exact (mul_eq_zero.1 this).resolve_left hw

/-! ### The symplectic form of the real waves -/

/-- **The symplectic form of the real waves** `x cos(k·X) + p sin(k·X)`, from a symmetric form of the amplitudes. -/
def waveForm {V : Type*} [AddCommGroup V] [Module ℝ V] (g : LinearMap.BilinForm ℝ V) : (V × V) →ₗ[ℝ] (V × V) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => g a.1 b.2 - g a.2 b.1) (fun a a' b => by simp; ring) (fun c a b => by simp; ring) (fun a b b' => by simp; ring) (fun c a b => by simp; ring)

theorem waveForm_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (g : LinearMap.BilinForm ℝ V) (a b : V × V) : waveForm g a b = g a.1 b.2 - g a.2 b.1 := rfl

/-- **The current of a quadratic action between two real waves of one momentum.** For the density `B(k⊗v, k⊗v)` the momentum conjugate to `ψ` through `m` is `A(v, ψ) = 2B(k⊗v, m⊗ψ)`, and `A(x, y) + A(y, x)` is the derivative along `m`
of the polarized symbol, `fluxOf`. The mean over the phase of `A(∂φ, ψ) − A(∂ψ, φ)` is minus half the form `waveForm` of `fluxOf`. -/
theorem current_mean {V : Type*} [AddCommGroup V] [Module ℝ V] (A g : LinearMap.BilinForm ℝ V) (hg : ∀ x y, g x y = A x y + A y x) (a b : V × V) :
    (∫ t in (0 : ℝ)..2 * Real.pi, (A (-Real.sin t • a.1 + Real.cos t • a.2) (Real.cos t • b.1 + Real.sin t • b.2) - A (-Real.sin t • b.1 + Real.cos t • b.2) (Real.cos t • a.1 + Real.sin t • a.2))) / (2 * Real.pi) =
      -(1 / 2) * waveForm g a b := by
  have hπ := Real.pi_ne_zero
  have e : (fun t : ℝ => A (-Real.sin t • a.1 + Real.cos t • a.2) (Real.cos t • b.1 + Real.sin t • b.2) - A (-Real.sin t • b.1 + Real.cos t • b.2) (Real.cos t • a.1 + Real.sin t • a.2)) =
      fun t => (A a.2 b.2 - A a.1 b.1 - (A b.2 a.2 - A b.1 a.1)) * (Real.sin t * Real.cos t) + ((A a.2 b.1 - A b.2 a.1) * Real.cos t ^ 2 + (A b.1 a.2 - A a.1 b.2) * Real.sin t ^ 2) := by
    funext t; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  rw [e, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_sin_mul_cos₁, integral_cos_sq, integral_sin_sq]
  simp
  rw [waveForm_apply, hg, hg]; field_simp; ring

/-- the current `⟨φ, ∂ψ⟩ − ⟨ψ, ∂φ⟩` of two real waves of one momentum has the same value at every phase, and it is this form -/
theorem wave_current {V : Type*} [AddCommGroup V] [Module ℝ V] (g : LinearMap.BilinForm ℝ V) (hg : ∀ x y, g x y = g y x) (a b : V × V) (t : ℝ) :
    g (Real.cos t • a.1 + Real.sin t • a.2) (-Real.sin t • b.1 + Real.cos t • b.2) - g (Real.cos t • b.1 + Real.sin t • b.2) (-Real.sin t • a.1 + Real.cos t • a.2) = waveForm g a b := by
  have hc := Real.sin_sq_add_cos_sq t
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, waveForm_apply, hg b.1 a.1, hg b.1 a.2, hg b.2 a.1, hg b.2 a.2]
  linear_combination (g a.1 b.2 - g a.2 b.1) * hc

variable {κ : Type} [Fintype κ]

/-- the waves of the carrier at a finite family of momenta: two amplitudes in each -/
abbrev Waves (κ : Type) := κ → Rad × Rad

/-- **The symplectic form of the carrier** on the waves of a finite family of momenta: at the momentum `i` the form `w i · radForm (c₂ i) (c₁ i)` of the transverse parts. -/
def carrierOmega (w c₂ c₁ : κ → ℝ) : Waves κ →ₗ[ℝ] Waves κ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, waveForm (w i • radForm (c₂ i) (c₁ i)) (x i) (y i)) (fun a a' b => by simp [Finset.sum_add_distrib]) (fun c a b => by simp [Finset.mul_sum]) (fun a b b' => by simp [Finset.sum_add_distrib])
    (fun c a b => by simp [Finset.mul_sum])

theorem carrierOmega_apply (w c₂ c₁ : κ → ℝ) (x y : Waves κ) :
    carrierOmega w c₂ c₁ x y = ∑ i, w i * (radForm (c₂ i) (c₁ i) (x i).1 (y i).2 - radForm (c₂ i) (c₁ i) (x i).2 (y i).1) := by
  show ∑ i, _ = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [waveForm_apply]; simp; ring

/-- it is antisymmetric -/
theorem carrierOmega_anti (w c₂ c₁ : κ → ℝ) (x y : Waves κ) : carrierOmega w c₂ c₁ y x = -carrierOmega w c₂ c₁ x y := by
  rw [carrierOmega_apply, carrierOmega_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [radForm_symm _ _ (y i).1, radForm_symm _ _ (y i).2]; ring

/-- it is nondegenerate -/
theorem carrierOmega_nondeg [DecidableEq κ] {w c₂ c₁ : κ → ℝ} (hw : ∀ i, w i ≠ 0) (h₂ : ∀ i, c₂ i ≠ 0) (h₁ : ∀ i, c₁ i ≠ 0) (x : Waves κ) (h : ∀ y, carrierOmega w c₂ c₁ x y = 0) : x = 0 := by
  have key : ∀ i (b : Rad × Rad), radForm (c₂ i) (c₁ i) (x i).1 b.2 - radForm (c₂ i) (c₁ i) (x i).2 b.1 = 0 := fun i b => by
    have := h (Pi.single i b)
    rw [carrierOmega_apply, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (by simp), Pi.single_eq_same] at this
    exact (mul_eq_zero.1 this).resolve_left (hw i)
  funext i
  refine Prod.ext (radForm_nondeg (h₂ i) (h₁ i) fun y => ?_) (radForm_nondeg (h₂ i) (h₁ i) fun y => ?_)
  · simpa using key i (0, y)
  · simpa using key i (y, 0)

/-- no wave of the strain pairs with a wave of the phase -/
theorem carrierOmega_sectors (w c₂ c₁ : κ → ℝ) {x y : Waves κ} (hx : ∀ i, (x i).1.2 = 0 ∧ (x i).2.2 = 0) (hy : ∀ i, (y i).1.1 = 0 ∧ (y i).2.1 = 0) : carrierOmega w c₂ c₁ x y = 0 := by
  rw [carrierOmega_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [radForm_apply, radForm_apply, (hx i).1, (hx i).2, (hy i).1, (hy i).2]; simp

/-- **The symplectic form of the joint action** with the constants `s`, `c`, `z` on the waves at the momenta `i`: half of the form of `carrier_form` (the mean current through the opposite conormal, `current_mean`), `D = √|G|`, and `w i = v (k_i·m)` with `v` the volume that normalizes the waves. Its
values are actions, in the unit of the joint action. -/
noncomputable def actionOmega (s c z D : ℝ) (w : κ → ℝ) : Waves κ →ₗ[ℝ] Waves κ →ₗ[ℝ] ℝ := carrierOmega w (fun _ => -(D / 2) * c) fun _ => -(D / 2) * (8 * s * z)

end QEG.Unification.Chain
