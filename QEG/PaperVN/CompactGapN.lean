module

public import Mathlib

/-!
# Gap of the compact block in the sectors odd under one parity (Paper V, Supp. Prop S2.9 (iv); Thm 12.4 (ii))

* `one_sub_cos_ge`: `1 − cos x ≥ κ x²/2` for `|x| ≤ 12/5`, with `κ = (1 − (12/5)²/24)² = (19/25)²`
  (from `1 − cos x = 2 sin²(x/2)` and `sin y ≥ y − y³/6`).
* `faceAct`, `mode_parities`: `Π_j` acts on the six face holonomies by `φ_f ↦ −φ_{π_j f}`; the antisymmetric mode of
  the pair orthogonal to `e_k` is even under `Π_k` and odd under the other two, the symmetric zero-sum modes are odd
  under all three.
* `one_odd_needs_two`: a harmonic state whose parity is odd under exactly one `Π_j` has an odd number of quanta in at
  least one triplet mode and in at least one doublet mode, so its harmonic energy is at least `Z + 2 + √6`.
* `sector_bound`: the localization bound `min(0.76·(5 + 2√6), 0.75/g²) − (g²/2)·6·(π/2)² ≥ 5.3922 + 1.4` at
  `g² = 4πα`.
-/

@[expose] public section

namespace QEG.PaperVN.CompactGap

/-- **Quadratic lower bound of the Wilson term on the inner region.** -/
theorem one_sub_cos_ge {x : ℝ} (hx : |x| ≤ 12 / 5) : (19 / 25 : ℝ) ^ 2 * x ^ 2 / 2 ≤ 1 - Real.cos x := by
  have hsym : ∀ y : ℝ, 0 ≤ y → y ≤ 12 / 5 → (19 / 25 : ℝ) ^ 2 * y ^ 2 / 2 ≤ 1 - Real.cos y := by
    intro y hy0 hy1
    have hc : 1 - Real.cos y = 2 * Real.sin (y / 2) ^ 2 := by
      have h2 := Real.sin_sq_add_cos_sq (y / 2)
      have e : Real.cos y = Real.cos (2 * (y / 2)) := by ring_nf
      rw [e, Real.cos_two_mul]; nlinarith
    set z := y / 2 with hz
    have hz0 : 0 ≤ z := by positivity
    have hz1 : z ≤ 6 / 5 := by linarith
    have hs := Real.sin_ge_sub_cube hz0
    have hpos : 0 ≤ z - z ^ 3 / 6 := by nlinarith [sq_nonneg z]
    have hfac : (19 / 25 : ℝ) * z ≤ z - z ^ 3 / 6 := by
      have : z ^ 2 ≤ 36 / 25 := by nlinarith
      nlinarith
    have hsq : ((19 / 25 : ℝ) * z) ^ 2 ≤ Real.sin z ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hfac.trans hs) 2
    rw [hc]
    have : y = 2 * z := by rw [hz]; ring
    rw [this]; nlinarith
  rcases le_total 0 x with h | h
  · exact hsym x h (by rw [abs_of_nonneg h] at hx; exact hx)
  · have := hsym (-x) (by linarith) (by rw [abs_of_nonpos h] at hx; linarith)
    rwa [Real.cos_neg, neg_sq] at this

/-! ## Parities of the harmonic modes -/

/-- Faces `0,1 ⊥ e₀`, `2,3 ⊥ e₁`, `4,5 ⊥ e₂`: the pair of a face, its opposite face and its sign in the pair. -/
def pairOf : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]
def opp : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
def sgn : Fin 6 → ℤ := ![1, -1, 1, -1, 1, -1]

/-- `π_j` exchanges the pair orthogonal to `e_j`. -/
def piFace (j : Fin 3) (f : Fin 6) : Fin 6 := if pairOf f = j then opp f else f

/-- `Π_j` reverses the orientation of every face: `(Π_j φ)_f = −φ_{π_j f}`. -/
def faceAct (j : Fin 3) (φ : Fin 6 → ℤ) : Fin 6 → ℤ := fun f => -φ (piFace j f)

/-- The antisymmetric mode of the pair orthogonal to `e_k`. -/
def antiMode (k : Fin 3) : Fin 6 → ℤ := fun f => if pairOf f = k then sgn f else 0

/-- The two symmetric zero-sum modes. -/
def symMode1 : Fin 6 → ℤ := ![1, 1, -1, -1, 0, 0]
def symMode2 : Fin 6 → ℤ := ![1, 1, 1, 1, -2, -2]

/-- **Mode parities**: `Π_j(anti_k) = anti_k` for `j = k` and `−anti_k` otherwise; the symmetric modes are odd under
every `Π_j`. -/
theorem mode_parities :
    (∀ j k : Fin 3, faceAct j (antiMode k) = if j = k then antiMode k else -antiMode k) ∧
    (∀ j : Fin 3, faceAct j symMode1 = -symMode1 ∧ faceAct j symMode2 = -symMode2) := by
  refine ⟨fun j k => ?_, fun j => ⟨?_, ?_⟩⟩ <;> funext f <;> revert f <;> (try revert k) <;> revert j <;>
    decide

/-! ## Sectors odd under one parity -/

/-- Parity of a harmonic state from the parities `n mod 2` of the occupations of the three triplet modes and the two
doublet modes: triplet `k` contributes `𝟙 − e_k`, each doublet mode `𝟙`. -/
def statePar (t : Fin 3 → ZMod 2) (d : Fin 2 → ZMod 2) : Fin 3 → ZMod 2 :=
  fun i => (∑ k, t k * (if i = k then 0 else 1)) + (d 0 + d 1)

def wt3 (s : Fin 3 → ZMod 2) : ℕ := (Finset.univ.filter fun i => s i = 1).card

/-- **One odd parity needs a triplet quantum and a doublet quantum.** -/
theorem one_odd_needs_two :
    ∀ (t : Fin 3 → ZMod 2) (d : Fin 2 → ZMod 2), wt3 (statePar t d) = 1 →
      (∃ k, t k = 1) ∧ (∃ k, d k = 1) := by
  decide

/-- Harmonic energy of a state with at least one triplet quantum (frequency 2) and one doublet quantum (`√6`):
at least `Z + 2 + √6` with `Z = 3 + √6`, i.e. `5 + 2√6`. -/
theorem harmonic_level (nT nD : ℕ) (hT : 1 ≤ nT) (hD : 1 ≤ nD) :
    5 + 2 * Real.sqrt 6 ≤ (3 + Real.sqrt 6) + 2 * nT + Real.sqrt 6 * nD := by
  have h6 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg _
  have h1 : (1 : ℝ) ≤ nT := by exact_mod_cast hT
  have h2 : (1 : ℝ) ≤ nD := by exact_mod_cast hD
  nlinarith

/-! ## The localization bound -/

/-- **The sector bound** at `g² = 4πα`: the inner harmonic level `0.76·(5 + 2√6)`, the outer Wilson floor `0.75/g²` and
the localization error `(g²/2)·6·(π/2)²` give a lowest level at least `1.4` above the Rayleigh–Ritz ground value
`5.3922`. -/
theorem sector_bound :
    let g2 := 4 * Real.pi * (1 / 137.035999084)
    5.3922 + 1.4 ≤ min (19 / 25 * (5 + 2 * Real.sqrt 6)) (0.75 / g2) - g2 / 2 * 6 * (Real.pi / 2) ^ 2 := by
  intro g2
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have h6 : (2.4494 : ℝ) < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hg1 : g2 ≤ 4 * 3.141593 / 137.035999084 := by
    simp only [g2]; rw [show 4 * Real.pi * (1 / 137.035999084) = 4 * Real.pi / 137.035999084 by ring]
    gcongr
  have hg0 : 0 < g2 := by simp only [g2]; positivity
  have hout : 7.522 ≤ 0.75 / g2 := by
    rw [le_div_iff₀ hg0]; nlinarith
  have hin : 7.522 ≤ 19 / 25 * (5 + 2 * Real.sqrt 6) := by nlinarith
  have hmin : 7.522 ≤ min (19 / 25 * (5 + 2 * Real.sqrt 6)) (0.75 / g2) := le_min hin hout
  have herr : g2 / 2 * 6 * (Real.pi / 2) ^ 2 ≤ 0.69 := by
    have : (Real.pi / 2) ^ 2 ≤ (3.141593 / 2) ^ 2 := by gcongr
    nlinarith
  linarith

end QEG.PaperVN.CompactGap
