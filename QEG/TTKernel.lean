module

public import QEG.Return

@[expose] public section

/-!
# QEG, Paper I, Proposition 7.2: transverse quotient of the massless tensor

Null coordinates `(x⁺, x⁻, x^A)`, `A = 1, …, n` with `n = D - 2`, `G₊₋ = 1`, a Euclidean
transverse metric, and `k = κ dx⁺` with `κ ≠ 0`, so `k^μ = κ δ^μ_-` and `k² = 0`.
At `k² = 0` the Fierz–Pauli Euler symbol is
`E_{μν}(h) = -k_μ k^ρ h_{ρν} - k_ν k^ρ h_{ρμ} + k_μ k_ν h + G_{μν} k^ρ k^σ h_{ρσ}`.

* `euler_kernel_iff`: `E(h) = 0` exactly when `h₋₋ = 0`, `h₋A = 0` and `δ^{AB} h_{AB} = 0`.
* `gauge_in_kernel`: the relabellings `δh_{μν} = k_μ ξ_ν + k_ν ξ_μ` lie in the kernel.
* `kernel_mod_gauge`: modulo relabellings, every element of the kernel is its
  transverse traceless part.
* `tt_quotient`: the transverse part is a bijection from the kernel modulo
  relabellings onto `Sym²₀(ℝ^{D-2})` (symmetric traceless `n × n` tensors).
-/

namespace QEG.TT

variable {n : ℕ}

/-- Null-coordinate indices: `inl 0 = +`, `inl 1 = -`, `inr A` transverse. -/
abbrev Idx (n : ℕ) := Fin 2 ⊕ Fin n

def plus : Idx n := .inl 0
def minus : Idx n := .inl 1

/-- The metric `G₊₋ = G₋₊ = 1`, `G_{AB} = δ_{AB}` (its own inverse). -/
def G : Idx n → Idx n → ℝ
  | .inl a, .inl b => if a = b then 0 else 1
  | .inr A, .inr B => if A = B then 1 else 0
  | _, _ => 0

/-- `k_μ = κ δ_μ^+`. -/
def kl (κ : ℝ) : Idx n → ℝ
  | .inl 0 => κ
  | _ => 0

/-- `k^μ = G^{μν} k_ν = κ δ^μ_-`. -/
def ku (κ : ℝ) : Idx n → ℝ
  | .inl 1 => κ
  | _ => 0

/-- `k^μ = G^{μν} k_ν`, and `k² = 0`. -/
theorem ku_eq (κ : ℝ) (μ : Idx n) : ku κ μ = ∑ ν, G μ ν * kl κ ν := by
  rcases μ with a | A
  · fin_cases a <;> simp [ku, kl, G, Fintype.sum_sum_type, Fin.sum_univ_two]
  · simp [ku, kl, G, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem null (κ : ℝ) : ∑ μ : Idx n, kl κ μ * ku κ μ = (0 : ℝ) := by
  simp [ku, kl, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- The trace `h = G^{μν} h_{μν}`. -/
noncomputable def tr (h : Idx n → Idx n → ℝ) : ℝ := ∑ μ, ∑ ν, G μ ν * h μ ν

/-- The Fierz–Pauli Euler symbol at a null `k`. -/
noncomputable def E (κ : ℝ) (h : Idx n → Idx n → ℝ) (μ ν : Idx n) : ℝ :=
  -kl κ μ * (∑ ρ, ku κ ρ * h ρ ν) - kl κ ν * (∑ ρ, ku κ ρ * h ρ μ) +
    kl κ μ * kl κ ν * tr h + G μ ν * (∑ ρ, ∑ σ, ku κ ρ * ku κ σ * h ρ σ)

/-- A symmetric tensor. -/
def Symm (h : Idx n → Idx n → ℝ) : Prop := ∀ μ ν, h μ ν = h ν μ

theorem tr_symm (h : Idx n → Idx n → ℝ) (hs : Symm h) :
    tr h = 2 * h (.inl 0) (.inl 1) + ∑ A, h (.inr A) (.inr A) := by
  unfold tr
  simp [G, Fintype.sum_sum_type, Fin.sum_univ_two]
  rw [hs (.inl 1) (.inl 0)]
  ring

/-- The components of the Euler symbol. -/
theorem E_comp (κ : ℝ) (h : Idx n → Idx n → ℝ) (hs : Symm h) :
    (∀ A B, E κ h (.inr A) (.inr B) = (if A = B then 1 else 0) * (κ ^ 2 * h (.inl 1) (.inl 1))) ∧
    (∀ A, E κ h (.inl 0) (.inr A) = -(κ ^ 2 * h (.inl 1) (.inr A))) ∧
    (∀ A, E κ h (.inr A) (.inl 0) = -(κ ^ 2 * h (.inl 1) (.inr A))) ∧
    E κ h (.inl 0) (.inl 0) = κ ^ 2 * ∑ A, h (.inr A) (.inr A) ∧
    E κ h (.inl 0) (.inl 1) = 0 ∧ E κ h (.inl 1) (.inl 0) = 0 ∧
    E κ h (.inl 1) (.inl 1) = 0 ∧
    (∀ A, E κ h (.inl 1) (.inr A) = 0) ∧ (∀ A, E κ h (.inr A) (.inl 1) = 0) := by
  have htr := tr_symm h hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B; simp [E, G, kl, ku, Fintype.sum_sum_type, Fin.sum_univ_two]; ring
  · intro A; simp [E, G, kl, ku, Fintype.sum_sum_type, Fin.sum_univ_two]; ring
  · intro A; simp [E, G, kl, ku, Fintype.sum_sum_type, Fin.sum_univ_two]; rw [hs]; ring
  · simp only [E, htr]; simp [G, kl, ku, Fintype.sum_sum_type, Fin.sum_univ_two]
    rw [hs (.inl 1) (.inl 0)]; ring
  · simp [E, G, kl, ku, Fintype.sum_sum_type, Fin.sum_univ_two]; ring
  · simp [E, G, kl, ku, Fintype.sum_sum_type, Fin.sum_univ_two]; ring
  · simp [E, G, kl, ku, Fintype.sum_sum_type, Fin.sum_univ_two]
  · intro A; simp [E, G, kl, ku, Fintype.sum_sum_type, Fin.sum_univ_two]
  · intro A; simp [E, G, kl, ku, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- **The kernel of the Euler symbol.** For `D ≥ 3` (`n ≥ 1`) and `κ ≠ 0`, a symmetric
`h` has `E(h) = 0` exactly when `h₋₋ = 0`, `h₋A = 0` and `δ^{AB} h_{AB} = 0`. -/
theorem euler_kernel_iff (hn : 0 < n) (κ : ℝ) (hκ : κ ≠ 0) (h : Idx n → Idx n → ℝ)
    (hs : Symm h) :
    (∀ μ ν, E κ h μ ν = 0) ↔
      h (.inl 1) (.inl 1) = 0 ∧ (∀ A, h (.inl 1) (.inr A) = 0) ∧ ∑ A, h (.inr A) (.inr A) = 0 := by
  obtain ⟨hAB, hpA, hAp, hpp, hpm, hmp, hmm, hmA, hAm⟩ := E_comp κ h hs
  have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  constructor
  · intro hE
    refine ⟨?_, ?_, ?_⟩
    · have := hE (.inr ⟨0, hn⟩) (.inr ⟨0, hn⟩)
      rw [hAB] at this; simp at this
      exact this.resolve_left hκ
    · intro A
      have := hE (.inl 0) (.inr A)
      rw [hpA] at this
      have := neg_eq_zero.mp this
      exact (mul_eq_zero.mp this).resolve_left hκ2
    · have := hE (.inl 0) (.inl 0)
      rw [hpp] at this
      exact (mul_eq_zero.mp this).resolve_left hκ2
  · rintro ⟨h1, h2, h3⟩ μ ν
    rcases μ with a | A <;> rcases ν with b | B
    · fin_cases a <;> fin_cases b
      · simp [hpp, h3]
      · exact hpm
      · exact hmp
      · exact hmm
    · fin_cases a
      · simp [hpA, h2]
      · exact hmA B
    · fin_cases b
      · simp [hAp, h2]
      · exact hAm A
    · simp [hAB, h1]

/-- The relabelling `δh_{μν} = k_μ ξ_ν + k_ν ξ_μ`. -/
def gauge (κ : ℝ) (ξ : Idx n → ℝ) (μ ν : Idx n) : ℝ := kl κ μ * ξ ν + kl κ ν * ξ μ

theorem gauge_symm (κ : ℝ) (ξ : Idx n → ℝ) : Symm (gauge κ ξ) := by
  intro μ ν; unfold gauge; ring

/-- **Relabellings lie in the kernel.** -/
theorem gauge_in_kernel (κ : ℝ) (ξ : Idx n → ℝ) (μ ν : Idx n) : E κ (gauge κ ξ) μ ν = 0 := by
  obtain ⟨hAB, hpA, hAp, hpp, hpm, hmp, hmm, hmA, hAm⟩ := E_comp κ (gauge κ ξ) (gauge_symm κ ξ)
  rcases μ with a | A <;> rcases ν with b | B
  · fin_cases a <;> fin_cases b
    · simp [hpp, gauge, kl]
    · exact hpm
    · exact hmp
    · exact hmm
  · fin_cases a
    · simp [hpA, gauge, kl]
    · exact hmA B
  · fin_cases b
    · simp [hAp, gauge, kl]
    · exact hAm A
  · rw [hAB]; simp [gauge, kl]

/-- The transverse part `h_{AB}`, extended by zero. -/
def ttPart (h : Idx n → Idx n → ℝ) : Idx n → Idx n → ℝ
  | .inr A, .inr B => h (.inr A) (.inr B)
  | _, _ => 0

/-- **Modulo relabellings, an element of the kernel is its transverse traceless part.**
The gauge parameters `ξ₊, ξ₋, ξ_A` remove `h₊₊`, `h₊₋`, `h₊A`. -/
theorem kernel_mod_gauge (κ : ℝ) (hκ : κ ≠ 0) (h : Idx n → Idx n → ℝ) (hs : Symm h)
    (h1 : h (.inl 1) (.inl 1) = 0) (h2 : ∀ A, h (.inl 1) (.inr A) = 0) :
    ∃ ξ : Idx n → ℝ, ∀ μ ν, h μ ν - gauge κ ξ μ ν = ttPart h μ ν := by
  let ξ : Idx n → ℝ
    | .inl 0 => h (.inl 0) (.inl 0) / (2 * κ)
    | .inl 1 => h (.inl 0) (.inl 1) / κ
    | .inr A => h (.inl 0) (.inr A) / κ
  refine ⟨ξ, fun μ ν => ?_⟩
  rcases μ with a | A <;> rcases ν with b | B
  · fin_cases a <;> fin_cases b <;> simp [gauge, kl, ttPart, ξ]
    · field_simp; try ring
    · field_simp; try ring
    · rw [hs]; field_simp; try ring
    · exact h1
  · fin_cases a <;> simp [gauge, kl, ttPart, ξ]
    · field_simp; try ring
    · exact h2 B
  · fin_cases b <;> simp [gauge, kl, ttPart, ξ]
    · rw [hs]; field_simp; try ring
    · rw [hs]; exact h2 A
  · simp [gauge, kl, ttPart]

/-- The transverse tensor of a symmetric traceless `n × n` tensor, as an element of
the kernel. -/
def embed (s : Fin n → Fin n → ℝ) : Idx n → Idx n → ℝ
  | .inr A, .inr B => s A B
  | _, _ => 0

/-- **Proposition 7.2.** The transverse part is a bijection from the kernel modulo
relabellings onto `Sym²₀(ℝ^{D-2})`:
(i) the transverse part of a kernel element is symmetric and traceless;
(ii) every symmetric traceless `s` is the transverse part of a kernel element;
(iii) two kernel elements with the same transverse part differ by a relabelling. -/
theorem tt_quotient (hn : 0 < n) (κ : ℝ) (hκ : κ ≠ 0) :
    (∀ h : Idx n → Idx n → ℝ, Symm h → (∀ μ ν, E κ h μ ν = 0) →
        (∀ A B, h (.inr A) (.inr B) = h (.inr B) (.inr A)) ∧ ∑ A, h (.inr A) (.inr A) = 0) ∧
    (∀ s : Fin n → Fin n → ℝ, (∀ A B, s A B = s B A) → ∑ A, s A A = 0 →
        Symm (embed s) ∧ (∀ μ ν, E κ (embed s) μ ν = 0) ∧ ∀ A B, embed s (.inr A) (.inr B) = s A B) ∧
    (∀ h h' : Idx n → Idx n → ℝ, Symm h → Symm h' → (∀ μ ν, E κ h μ ν = 0) → (∀ μ ν, E κ h' μ ν = 0) →
        (∀ A B, h (.inr A) (.inr B) = h' (.inr A) (.inr B)) →
        ∃ ξ, ∀ μ ν, h μ ν - h' μ ν = gauge κ ξ μ ν) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h hs hE
    exact ⟨fun A B => hs _ _, ((euler_kernel_iff hn κ hκ h hs).mp hE).2.2⟩
  · intro s hsym htr
    have hS : Symm (embed s) := by
      intro μ ν; rcases μ with a | A <;> rcases ν with b | B <;> simp [embed, hsym]
    refine ⟨hS, ?_, fun A B => rfl⟩
    rw [euler_kernel_iff hn κ hκ _ hS]
    exact ⟨rfl, fun A => rfl, by simpa [embed] using htr⟩
  · intro h h' hs hs' hE hE' hT
    obtain ⟨a1, a2, -⟩ := (euler_kernel_iff hn κ hκ h hs).mp hE
    obtain ⟨b1, b2, -⟩ := (euler_kernel_iff hn κ hκ h' hs').mp hE'
    obtain ⟨ξ, hξ⟩ := kernel_mod_gauge κ hκ h hs a1 a2
    obtain ⟨ξ', hξ'⟩ := kernel_mod_gauge κ hκ h' hs' b1 b2
    refine ⟨fun μ => ξ μ - ξ' μ, fun μ ν => ?_⟩
    have e1 := hξ μ ν
    have e2 := hξ' μ ν
    have hTT : ttPart h μ ν = ttPart h' μ ν := by
      rcases μ with a | A <;> rcases ν with b | B <;> simp [ttPart, hT]
    have hg : gauge κ (fun μ => ξ μ - ξ' μ) μ ν = gauge κ ξ μ ν - gauge κ ξ' μ ν := by
      simp [gauge]; ring
    rw [hg]
    linarith

/-! ## Dimension of the quotient -/

open Module in
/-- The trace of a symmetric tensor given by its coefficients on monomials:
`∑_A q({A, A})`. -/
noncomputable def traceQ (n : ℕ) : (Sym (Fin n) 2 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ A : Fin n, LinearMap.proj (R := ℝ) (φ := fun _ : Sym (Fin n) 2 => ℝ) (Sym.replicate 2 A)

theorem traceQ_surjective (hn : 0 < n) : Function.Surjective (traceQ n) := by
  intro c
  classical
  refine ⟨Pi.single (Sym.replicate 2 (⟨0, hn⟩ : Fin n)) c, ?_⟩
  simp only [traceQ, LinearMap.sum_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro b _ hb
    have : Sym.replicate 2 b ≠ Sym.replicate 2 (⟨0, hn⟩ : Fin n) := by
      intro h
      exact hb ((Sym.replicate_right_injective (by norm_num)) h)
    exact Pi.single_eq_of_ne this _
  · simp

open Module in
/-- **`dim Sym²₀(ℝ^{D-2}) = C(D-1, 2) - 1 = D(D-3)/2`.** -/
theorem finrank_traceless (hn : 0 < n) :
    finrank ℝ (LinearMap.ker (traceQ n)) = (n + 1).choose 2 - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (traceQ n)
  rw [LinearMap.range_eq_top.mpr (traceQ_surjective hn), finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Sym.card_sym_eq_choose, Fintype.card_fin] at h
  have : n + 2 - 1 = n + 1 := by omega
  rw [this] at h
  omega

/-- With `n = D - 2`: `C(D-1, 2) - 1 = D(D-3)/2`, i.e. `2 (C(D-1,2) - 1) = D (D-3)`. -/
theorem tt_dim (D : ℕ) (hD : 3 ≤ D) : 2 * ((D - 2 + 1).choose 2 - 1) = D * (D - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, D = m + 3 := ⟨D - 3, by omega⟩
  have h1 : m + 3 - 2 + 1 = m + 2 := by omega
  rw [h1, Nat.choose_two_right]
  have h2 : (m + 2) * (m + 2 - 1) = (m + 2) * (m + 1) := by congr 1
  rw [h2]
  have h3 : (m + 2) * (m + 1) / 2 = ((m + 2) * (m + 1)) / 2 := rfl
  have heven : 2 ∣ (m + 2) * (m + 1) := by
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨(r + 1) * (2 * r + 1), by subst hr; ring⟩
    · exact ⟨(2 * r + 3) * (r + 1), by subst hr; ring⟩
  obtain ⟨q, hq⟩ := heven
  rw [hq, Nat.mul_div_cancel_left q (by norm_num)]
  have : m + 3 - 3 = m := by omega
  rw [this]
  have hq1 : 1 ≤ q := by nlinarith
  have : 2 * (q - 1) = 2 * q - 2 := by omega
  rw [this, ← hq]
  ring_nf
  omega

end QEG.TT
