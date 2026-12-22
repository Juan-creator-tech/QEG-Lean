module

public import QEG.PaperI.QuarterTurn

/-!
# Paper I: the data read on the transverse blocks can be fulfilled

For a primitive realization in `D = 4` whose comparison has inertia `(1, 3)` with `ds` along the distinguished sign,
the return of the field block given by the quarter turn (`Fr.turn`), with frequencies `ω_ξ = |ξ|/|ds|`, satisfies on
every transverse block all the conditions of `PlaneData` (`exists_plane`): the recorded inertia form is preserved, and
the orbits of the returned data are histories of the block.
-/

@[expose] public section

namespace QEG.PaperI.FieldBlock.RetWitness

open Matrix QEG.TT QEG.PaperI QEG.PaperI.Symbol Hist Block PrimitiveRealization FieldReturn Polynomial MeasureTheory

/-- The symbol `c z` of a propagating block is a primitive unmarked candidate. -/
theorem linear_primitive (hODE : Cited.ConstantCoefficientDimension) (c : ℝ) (hc : c ≠ 0) (Φ : PoleContent.Sym)
    (e : Φ.1 = C c * Polynomial.X) : (PoleContent.genGrading hODE).PrimitiveUnmarked Φ := by
  have hd : Φ.1.natDegree = 1 := by rw [e]; exact natDegree_C_mul_X c hc
  refine ⟨⟨fun _ => 1, fun h => by have := congrFun h 0; simp at this, contDiff_const, fun s => ?_⟩, ?_, ?_⟩
  · refine Finset.sum_eq_zero fun i _ => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have : (PoleContent.histPoly Φ.1).coeff 0 = 0 := by
        unfold PoleContent.histPoly
        rw [e, coeff_zero_eq_eval_zero]; simp
      simp [this]
    · have : iteratedDeriv i (fun _ : ℝ => (1 : ℝ)) s = 0 := by rw [iteratedDeriv_const]; simp [hi.ne']
      rw [this, mul_zero]
  · show 0 < Φ.1.natDegree; omega
  · show PoleContent.histDim Φ.1 = 2
    rw [PoleContent.histDim_eq hODE, hd]

/-- On a definite plane the traceless symmetric tensors are irreducible. -/
theorem definite_irreducible {s : ℝ} (hs : s ≠ 0) {U : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)} (hU : U ≠ ⊥)
    (hle : U ≤ ttSub !![s, 0; 0, s]) (hinv : TTInvariant !![s, 0; 0, s] U) : U = ttSub !![s, 0; 0, s] := by
  obtain ⟨h, hh, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  have shape : ∀ k ∈ ttSub !![s, 0; 0, s], k 1 0 = k 0 1 ∧ k 1 1 = -k 0 0 := by
    rintro k ⟨k1, k2⟩
    refine ⟨congrFun (congrFun k1 0) 1, ?_⟩
    simp [Matrix.trace, vecMul, dotProduct, Fin.sum_univ_two] at k2
    have : s * (k 0 0 + k 1 1) = 0 := by linear_combination k2
    linarith [(mul_eq_zero.1 this).resolve_left hs]
  obtain ⟨a1, a2⟩ := shape h (hle hh)
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr : r * r = 1 / 2 := by simp only [r]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  let Λ : Matrix (Fin 2) (Fin 2) ℝ := !![r, -r; r, r]
  have hr2 : r ^ 2 = 1 / 2 := by rw [sq]; exact hr
  have h2 := hinv Λ (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Λ, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | (linear_combination (2 * s) * hr) | ring)
    (by simp [Λ, Matrix.det_fin_two]; linear_combination 2 * hr) h hh
  have hN : h 0 0 ^ 2 + h 0 1 ^ 2 ≠ 0 := by
    intro hz; apply h0
    have b1 : h 0 0 = 0 := by nlinarith [sq_nonneg (h 0 0), sq_nonneg (h 0 1)]
    have b2 : h 0 1 = 0 := by nlinarith [sq_nonneg (h 0 0), sq_nonneg (h 0 1)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [a1, a2, b1, b2]
  refine le_antisymm hle fun k hk => ?_
  obtain ⟨c1, c2⟩ := shape k hk
  have : k = ((k 0 0 * h 0 0 + k 0 1 * h 0 1) / (h 0 0 ^ 2 + h 0 1 ^ 2)) • h +
      ((k 0 1 * h 0 0 - k 0 0 * h 0 1) / (h 0 0 ^ 2 + h 0 1 ^ 2)) • (Λ * h * Λᵀ) := by
    have e : Λ * h * Λᵀ = !![-h 0 1, h 0 0; h 0 0, h 0 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Λ, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two, a1, a2]
      · linear_combination (-2 * h 0 1) * hr
      · linear_combination (2 * h 0 0) * hr
      · linear_combination (2 * h 0 0) * hr
      · linear_combination (2 * h 0 1) * hr
    rw [e]
    ext i j; fin_cases i <;> fin_cases j <;> simp [a1, a2, c1, c2] <;> field_simp <;> ring
  rw [this]
  exact U.add_mem (U.smul_mem _ hh) (U.smul_mem _ h2)

/-- **A definite transverse plane is an unmarked block.** -/
theorem definite_unmarked (hODE : Cited.ConstantCoefficientDimension) {s : ℝ} (hs : s ≠ 0) :
    UnmarkedBlock hODE !![s, 0; 0, s] := by
  intro N hN E hE
  have hall : ∀ i, E i = ttSub !![s, 0; 0, s] := fun i => definite_irreducible hs (hE.1 i) (hE.2.1 i) (hE.2.2.1 i)
  have h1 : N = 1 := by
    by_contra hne
    have hd := hE.2.2.2.2.1.pairwiseDisjoint (show (⟨0, hN⟩ : Fin N) ≠ ⟨1, by omega⟩ by simp)
    simp only [Function.onFun, hall, disjoint_self] at hd
    exact hE.1 ⟨0, hN⟩ (by rw [hall]; exact hd)
  subst h1
  obtain ⟨⟨u, hu, hh⟩, -, h2⟩ := linear_primitive hODE 1 one_ne_zero PoleContent.simplePole (by simp [PoleContent.simplePole])
  refine ⟨⟨fun _ => u, fun h => hu (congrFun h 0), fun _ => hh⟩, ?_, ?_⟩
  · show 0 < 1 * (Polynomial.X : ℝ[X]).natDegree; simp
  · show 1 * PoleContent.histDim _ = 2
    rw [one_mul]; exact h2

/-! ### the adapted frame of a transverse covector -/

theorem exists_perp (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ∃ p q r : ℝ, p ^ 2 + q ^ 2 + r ^ 2 = 1 ∧ a * p + b * q + c * r = 0 := by
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨1, 0, 0, by norm_num, by rw [ha]; ring⟩
  · have hp : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    refine ⟨-b / √(a ^ 2 + b ^ 2), a / √(a ^ 2 + b ^ 2), 0, ?_, ?_⟩
    · rw [div_pow, div_pow, Real.sq_sqrt hp.le]; field_simp; ring
    · ring

/-- a rotation that carries the third spatial direction to a given covector -/
theorem exists_rot (k : I4 → ℝ) (hk0 : k (.inl 0) = 0) (hk : 0 < sq3 k) : ∃ Q : Matrix I4 I4 ℝ, Qᵀ * Q = 1 ∧
    (∀ s, Qᵀ * diagonal (sg s) * Q = diagonal (sg s)) ∧ Qᵀ *ᵥ (Pi.single (.inl 0) 1) = Pi.single (.inl 0) 1 ∧
    Qᵀ *ᵥ k = kv 0 (√(sq3 k)) ∧ Qᵀ * X k * Q = √(sq3 k) • X (kv 0 1) := by
  set K := √(sq3 k) with hK
  have hKp : 0 < K := Real.sqrt_pos.2 hk
  have hK2 : K ^ 2 = sq3 k := Real.sq_sqrt hk.le
  obtain ⟨a, ha⟩ : ∃ a, a = k (.inl 1) / K := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = k (.inr 0) / K := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = k (.inr 1) / K := ⟨_, rfl⟩
  have ka : k (.inl 1) = K * a := by rw [ha]; field_simp
  have kb : k (.inr 0) = K * b := by rw [hb]; field_simp
  have kc : k (.inr 1) = K * c := by rw [hc]; field_simp
  have h1 : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have : K ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) = K ^ 2 * 1 := by
      rw [mul_one]; conv_rhs => rw [hK2, sq3, ka, kb, kc]
      ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hKp.ne') this
  obtain ⟨p, q, r, h2, h3⟩ := exists_perp a b c h1
  let Q : Matrix I4 I4 ℝ := fromBlocks !![1, 0; 0, a] !![0, 0; p, b * r - c * q] !![0, b; 0, c] !![q, c * p - a * r; r, a * q - b * p]
  have hcr : (b * r - c * q) ^ 2 + (c * p - a * r) ^ 2 + (a * q - b * p) ^ 2 = 1 := by
    linear_combination (p ^ 2 + q ^ 2 + r ^ 2) * h1 + h2 - (a * p + b * q + c * r) * h3
  have hgen : ∀ s, Qᵀ * diagonal (sg s) * Q = diagonal (sg s) := fun s => by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, diagonal_apply, sg] <;>
      (first
        | linear_combination (-s) * h1
        | linear_combination (-s) * h2
        | linear_combination (-s) * h3
        | linear_combination (-s) * hcr
        | ring)
  have hQQ : Qᵀ * Q = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply] <;>
      (first
        | linear_combination h1
        | linear_combination h2
        | linear_combination h3
        | linear_combination hcr
        | ring)
  have hQk : Qᵀ *ᵥ k = kv 0 K := by
    funext i
    rcases i with i | i <;> fin_cases i <;>
      simp [Q, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks, kv, hk0, ka, kb, kc] <;>
      (first
        | linear_combination K * h1
        | linear_combination K * h3
        | ring)
  refine ⟨Q, hQQ, hgen, ?_, hQk, ?_⟩
  · funext i
    rcases i with i | i <;> fin_cases i <;> simp [Q, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks, Pi.single_apply]
  · obtain ⟨d, hd, h⟩ := X_conj Q (fun j => by rcases j with j | j <;> fin_cases j <;> simp [Q, fromBlocks])
      (fun j => by rcases j with j | j <;> fin_cases j <;> simp [Q, fromBlocks]) (kv 0 K)
    have hQ' : Q * Qᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hQQ
    have hk' : Q *ᵥ kv 0 K = k := by rw [← hQk, mulVec_mulVec, hQ', one_mulVec]
    have hd1 : d = 1 := by
      rw [hd, Matrix.det_fin_three]; simp [Q, fromBlocks]; linear_combination hcr
    rw [hk', hd1, one_smul] at h
    rw [h]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp [X, kv, fromBlocks]

theorem X_polM (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) (h0 : w 0 = -v 1) (h1 : w 1 = v 0) :
    X (kv 0 1) * polM (n := 2) 0 1 (v 0) (v 1) = polM 0 1 (w 0) (w 1) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [X, kv, fromBlocks, polM, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, single_apply, h0, h1]

variable {G : Matrix I4 I4 ℝ} {ds : I4 → ℝ}

/-- **The adapted frame**, in which the quarter turn is that of the helicity plane. -/
theorem Fr.adapted (f : Fr G ds) (ξ : I4 → ℝ) (hξ : Transverse G ds ξ) : ∃ g : Frame G ds ξ, g.σ = sg f.s ∧
    g.s0 = f.d0 ∧ g.t0 = √(sq3 (f.k ξ)) ∧
    ∀ v w : EuclideanSpace ℝ (Fin 2), w 0 = -v 1 → w 1 = v 0 →
      lmR (f.J ⟨ξ, hξ⟩) (g.lift (polL 0 1 v)) = g.lift (polL 0 1 w) := by
  have hpos := f.sq_pos hξ
  obtain ⟨Q, q1, q2, q3, q4, q5⟩ := exists_rot (f.k ξ) (f.k0 hξ) hpos
  have q1' : Q * Qᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 q1
  have back : ∀ x y : I4 → ℝ, Qᵀ *ᵥ (f.Fᵀ *ᵥ x) = y → x = (Qᵀ * f.Finv)ᵀ *ᵥ y := fun x y h => by
    have : f.Finvᵀ * Q * (Qᵀ * f.Fᵀ) = 1 := by
      calc _ = f.Finvᵀ * (Q * Qᵀ) * f.Fᵀ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [q1', Matrix.mul_one, f.invT']
    calc x = (f.Finvᵀ * Q * (Qᵀ * f.Fᵀ)) *ᵥ x := by rw [this, one_mulVec]
      _ = _ := by rw [← h, transpose_mul, transpose_transpose, mulVec_mulVec, mulVec_mulVec]; simp only [Matrix.mul_assoc]
  let g : Frame G ds ξ :=
    { F := f.F * Q
      Finv := Qᵀ * f.Finv
      F_inv := by
        calc Qᵀ * f.Finv * (f.F * Q) = Qᵀ * (f.Finv * f.F) * Q := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [f.inv, Matrix.mul_one, q1]
      σ := sg f.s
      σ_sign := fun μ => by
        simp only [sg]; split_ifs
        · exact f.hs
        · rcases f.hs with h | h <;> rw [h] <;> norm_num
      frame := by
        calc (f.F * Q)ᵀ * G * (f.F * Q) = Qᵀ * (f.Fᵀ * G * f.F) * Q := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [f.frame, q2]
      s0 := f.d0
      t0 := √(sq3 (f.k ξ))
      hds := back _ _ (by
        rw [f.hds, mulVec_smul, q3]
        funext i; rcases i with i | i <;> fin_cases i <;> simp [kv, Pi.single_apply])
      hξ := back _ _ q4 }
  refine ⟨g, rfl, rfl, rfl, fun v w h0 h1 => ?_⟩
  have hK := (Real.sqrt_pos.2 hpos).ne'
  have e : f.J ⟨ξ, hξ⟩ * mI (g.lift (polL 0 1 v)) = mI (g.lift (polL 0 1 w)) := by
    rw [g.mI_lift, g.mI_lift, Fr.J]
    show (√(sq3 (f.k ξ)))⁻¹ • (f.Finvᵀ * X (f.k ξ) * f.Fᵀ) * ((Qᵀ * f.Finv)ᵀ * polM 0 1 (v 0) (v 1) * (Qᵀ * f.Finv)) =
      (Qᵀ * f.Finv)ᵀ * polM 0 1 (w 0) (w 1) * (Qᵀ * f.Finv)
    rw [← X_polM v w h0 h1, transpose_mul, transpose_transpose, Matrix.smul_mul]
    have h5 : X (f.k ξ) * Q = √(sq3 (f.k ξ)) • (Q * X (kv 0 1)) := by
      calc X (f.k ξ) * Q = (Q * Qᵀ) * X (f.k ξ) * Q := by rw [q1', Matrix.one_mul]
        _ = Q * (Qᵀ * X (f.k ξ) * Q) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [q5, Matrix.mul_smul]
    calc _ = (√(sq3 (f.k ξ)))⁻¹ • (f.Finvᵀ * (X (f.k ξ) * ((f.Fᵀ * f.Finvᵀ) * Q)) * (polM 0 1 (v 0) (v 1) * (Qᵀ * f.Finv))) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [f.invT, Matrix.one_mul, h5, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hK, one_smul]
        simp only [Matrix.mul_assoc]
  ext p; exact congrFun (congrFun e p.1) p.2

/-- the frequencies `|ξ|/|ds|` -/
noncomputable def Fr.freq (f : Fr G ds) (ξ : Xi G ds) : ℝ := √(sq3 (f.k ξ.1)) / f.d0

/-- the return of the field block in `D = 4` -/
noncomputable def Fr.ret (f : Fr G ds) (Bearer : Type) [Unique Bearer] : FieldReturn Bearer G ds :=
  fieldReturn f.turn f.freq Bearer f.hq f.Gi_symm

theorem exp_zero' (Gen : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v) :
    NormedSpace.exp ((0 : ℝ) • Gen) v = v :=
  (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => NormedSpace.exp T v) (zero_smul ℝ Gen)).trans
    (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => T v) NormedSpace.exp_zero)

/-- a linear flow of the plane made of rotations has generator `β` times the quarter turn -/
theorem gen_rot (Gen : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (h : ∀ r : ℝ, ∃ θ, ∀ v, NormedSpace.exp (r • Gen) v = rotW θ v) :
    ∃ β : ℝ, ∀ v, Gen v 0 = -β * v 1 ∧ Gen v 1 = β * v 0 := by
  have hn : ∀ v, v 0 * Gen v 0 + v 1 * Gen v 1 = 0 := fun v => by
    have h1 : ∀ r : ℝ, (NormedSpace.exp (r • Gen) v 0) ^ 2 + (NormedSpace.exp (r • Gen) v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun r => by
      obtain ⟨θ, hθ⟩ := h r
      rw [hθ, (rotW_apply θ v).1, (rotW_apply θ v).2]
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq θ
    have hd := exp_apply_deriv0 Gen v
    have hz : NormedSpace.exp ((0 : ℝ) • Gen) v = v := by
      exact exp_zero' Gen v
    have hi : ∀ i, HasDerivAt (fun r : ℝ => NormedSpace.exp (r • Gen) v i) (Gen v i) 0 := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd)
    have h2 := ((hi 0).pow 2).add ((hi 1).pow 2)
    have h3 := h2.unique ((hasDerivAt_const (0 : ℝ) (v 0 ^ 2 + v 1 ^ 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall h1))
    simp only [hz] at h3
    norm_num at h3
    linarith
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have a0 := hn e0
  have a1 := hn e1
  have a2 := hn (e0 + e1)
  rw [map_add] at a2
  simp [e0, e1] at a0 a1 a2
  refine ⟨Gen e0 1, fun v => ?_⟩
  have hd : v = v 0 • e0 + v 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1]
  have : Gen v = v 0 • Gen e0 + v 1 • Gen e1 := by conv_lhs => rw [hd, map_add, map_smul, map_smul]
  rw [this]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0, e1]
  constructor
  · rw [a0]; linear_combination v 1 * (a2 - a0 - a1)
  · rw [a1]; ring

set_option maxHeartbeats 1600000 in
/-- **The data of every transverse block, for the return of the field block.** -/
theorem exists_plane {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel} [Unique M.Bearer]
    (P : PrimitiveRealization hODE M 2) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2))) (f : Fr P.G ds) (ξ : I4 → ℝ) (hξ : Transverse P.G ds ξ) :
    Nonempty (PlaneData P (f.ret M.Bearer) ξ hξ) := by
  obtain ⟨g, g1, g2, g3, hJ⟩ := f.adapted ξ hξ
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hA : g.σ (.inr 0) = -f.s := by rw [g1]; rfl
  have hB : g.σ (.inr 1) = -f.s := by rw [g1]; rfl
  have hun : 2 = 2 → UnmarkedBlock hODE !![g.σ (.inr 0), 0; 0, g.σ (.inr 1)] := fun _ => by
    rw [hA, hB]; exact definite_unmarked hODE (neg_ne_zero.2 f.s_ne)
  have hpair : 3 ≤ 2 → g.σ (.inr 0) = g.σ (.inr 1) := fun h => by omega
  have hσ := sign_eq g.σ_sign h01 hpair hun
  set ω := f.freq ⟨ξ, hξ⟩ with hω
  have hωne : ω ≠ 0 := div_ne_zero (Real.sqrt_pos.2 (f.sq_pos hξ)).ne' f.d0_ne
  -- the return of the plane is the rotation of angle `ω (b - a)`
  have hret : ∀ a b v, (planeBR (f.ret M.Bearer) hξ g h01 hσ).hist a v b = rotW ((b - a) * ω) v := by
    intro a b v
    have hR := ((f.ret M.Bearer).plane hξ g 0 1 h01 hσ).choose_spec.2
    have hsq : (g.σ (.inr 1)) ^ 2 = 1 := by rcases g.σ_sign (.inr 1) with h | h <;> rw [h] <;> norm_num
    have hmem : g.lift (polL 0 1 v) ∈ polT P.G⁻¹ ds ξ := (g.lift_mem _).2
      ⟨polM_symm 0 1 _ _, polM_kills 0 1 g.σ _ _ _ _, polM_kills 0 1 g.σ _ _ _ _, (polM_traces 0 1 h01 g.σ _ hσ rfl hsq _ _).2⟩
    have h1 := hR a b v ⟨_, hmem⟩ rfl
    rw [Fr.ret, fieldReturn_mode] at h1
    refine polL_inj 0 1 h01 (g.lift_inj (h1.symm.trans ?_))
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-v 1, v 0]
    have h2 := hJ v w rfl rfl
    show Real.cos ((b - a) * ω) • g.lift (polL 0 1 v) + Real.sin ((b - a) * ω) • lmR (f.J ⟨ξ, hξ⟩) (g.lift (polL 0 1 v)) = _
    rw [h2]
    have h3 : ∀ x y : ℝ, x • g.lift (polL 0 1 v) + y • g.lift (polL 0 1 w) = g.lift (polL 0 1 (x • v + y • w)) := fun x y => by
      simp only [map_add, map_smul]
    rw [h3]
    congr 2
    ext i; fin_cases i
    · simp [w, (rotW_apply _ v).1]; ring
    · simp [w, (rotW_apply _ v).2]; ring
  obtain ⟨cd, hcd, c, hc0, hc, -⟩ := P.tensor_pole_master hFFT hU
  have hBf := fun a b w w' => P.blockB_eq cd hcd c hc g.F g.Finv g.F_inv g.σ g.σ_sign g.frame 0 1 h01 hσ a b w w'
  refine ⟨{ f := g, A := 0, B := 1, hAB := h01, pair := hpair, unmarked := hun, single_form := ?_, hhist := ?_ }⟩
  · refine World.singleSubstrate_iff.2 ⟨⟨(default : M.Bearer), fun x : M.Bearer => Unique.eq_default x⟩, ?_⟩
    rintro ⟨⟨a, b⟩, v, w⟩ x y -
    have key : P.blockB g.Finv 0 1 g.s0 0 ((planeBR (f.ret M.Bearer) hξ g h01 hσ).hist a v b)
        ((planeBR (f.ret M.Bearer) hξ g h01 hσ).hist a w b) = P.blockB g.Finv 0 1 g.s0 0 v w := by
      rw [hret, hret, hBf, hBf, (rotW_apply _ v).1, (rotW_apply _ v).2, (rotW_apply _ w).1, (rotW_apply _ w).2]
      linear_combination (-(2 * c * (g.σ (.inl 0) * g.s0 ^ 2 + g.σ (.inl 1) * 0 ^ 2)) * (v 0 * w 0 + v 1 * w 1)) *
        Real.sin_sq_add_cos_sq ((b - a) * ω)
    cases x <;> cases y
    · rfl
    · exact key.symm
    · exact key
    · rfl
  · intro t Gen hrep
    have hrep' : ∀ a b v, rotW ((b - a) * ω) v = NormedSpace.exp ((t b - t a) • Gen) v := fun a b v => by
      rw [← hret]; exact hrep a b v
    obtain ⟨β, hβ⟩ := gen_rot Gen fun r => ⟨(t.symm r - t.symm 0) * ω, fun v => by
      rw [hrep', t.apply_symm_apply, t.apply_symm_apply, sub_zero]⟩
    have hβ0 : β ≠ 0 := by
      rintro rfl
      have hz : Gen = 0 := ContinuousLinearMap.ext fun v => by
        ext i; fin_cases i
        · simpa using (hβ v).1
        · simpa using (hβ v).2
      have h1 := hrep' 0 (Real.pi / ω) (EuclideanSpace.single 0 1)
      have h4 : NormedSpace.exp ((t (Real.pi / ω) - t 0) • Gen) (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 :=
        (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => NormedSpace.exp T (EuclideanSpace.single 0 1))
          (show (t (Real.pi / ω) - t 0) • Gen = (0 : ℝ) • Gen from ContinuousLinearMap.ext fun v => by
            rw [hz]; ext i; simp)).trans (exp_zero' Gen _)
      rw [h4, sub_zero, div_mul_cancel₀ _ hωne] at h1
      have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h1
      simp only [(rotW_apply _ _).1] at h2
      norm_num at h2
    have hω2 : ω ^ 2 * g.s0 ^ 2 = g.t0 ^ 2 := by
      rw [g2, g3, hω, Fr.freq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 f.d0_ne)]
    refine ⟨|ω| / |β|, div_pos (abs_pos.2 hωne) (abs_pos.2 hβ0), EuclideanSpace.single 0 1, fun h => by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h; simp at this, ?_⟩
    set κ := |ω| / |β|
    have hκ : κ ^ 2 * β ^ 2 = ω ^ 2 := by
      simp only [κ]; rw [div_pow, sq_abs, sq_abs, div_mul_cancel₀ _ (pow_ne_zero 2 hβ0)]
    let B := κ • Gen
    let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hBB : ∀ v, B (B v) = -(ω ^ 2) • v := fun v => by
      have e : B (B v) = (κ * κ) • Gen (Gen v) := by
        simp only [B, _root_.smul_apply, map_smul, smul_smul]
      rw [e]
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, (hβ _).1, (hβ _).2]; linear_combination (-v 0) * hκ
      · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, (hβ _).1, (hβ _).2]; linear_combination (-v 1) * hκ
    refine ⟨fun s => NormedSpace.exp (s • B) (B u₀), fun s => NormedSpace.exp (s • B) (B (B u₀)),
      fun s => exp_apply_deriv B u₀ s, fun s => exp_apply_deriv B (B u₀) s, fun s w' => ?_⟩
    have h0 : g.σ (.inl 0) = f.s := by rw [g1]; rfl
    have h1 : g.σ (.inl 1) = -f.s := by rw [g1]; rfl
    have h2 : NormedSpace.exp (s • B) (-ω ^ 2 • u₀) = -ω ^ 2 • NormedSpace.exp (s • B) u₀ :=
      (NormedSpace.exp (s • B)).map_smul _ _
    dsimp only
    rw [hBB, h2, hBf, hBf, h0, h1]
    simp only [PiLp.smul_apply, smul_eq_mul]
    change _ * (NormedSpace.exp (s • B) u₀ 0 * w' 0 + NormedSpace.exp (s • B) u₀ 1 * w' 1) - _ = 0
    linear_combination (2 * c * f.s * (NormedSpace.exp (s • B) u₀ 0 * w' 0 + NormedSpace.exp (s • B) u₀ 1 * w' 1)) * (-hω2)

end QEG.PaperI.FieldBlock.RetWitness
