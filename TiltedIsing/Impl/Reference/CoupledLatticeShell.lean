-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeComparisonNorm
public import TiltedIsing.Impl.Reference.LatticeCarry
import TiltedIsing.Impl.Reference.LabelledUnaryReserve
import TiltedIsing.Impl.Reference.LabelledNonlinearDifferenceSum
import TiltedIsing.Impl.Reference.SelectedOrdinaryInputBound
import Mathlib.Tactic

/-! # Coupled estimates for the trimmed lattice shell -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

section

variable {I : Fin 2 → Type*} (f : ∀ m, I m → ℕ)
variable (dirs : ∀ m i, Fin (f m i) → List (Fin 2))
variable (T κ ρ s r : ℝ) (site : ℤ × ℤ → ℝ × ℝ)

/-- Sum the ordinary and one-source comparison masses. Subtraction takes
place at signed coefficient level before either sector's mass is taken. -/
@[expose] noncomputable def nativeJetCoupledLatticeNorm
    (U : ∀ m : Fin 2, nativeJetLatticeFamilies m.val (f m) T κ ρ s r (dirs m) site) : ℝ :=
  ∑ m : Fin 2, nativeJetLatticeRealNorm m.val (f m) T κ ρ s r (dirs m) site (U m)

/-- The pair of signed lattice coefficient families in source degrees zero and one. -/
abbrev NativeJetLatticePair := ∀ m : Fin 2,
  nativeJetLatticeFamilies m.val (f m) T κ ρ s r (dirs m) site

local notation "Pair" => NativeJetLatticePair f dirs T κ ρ s r site
local notation "mass" => nativeJetCoupledLatticeNorm f dirs T κ ρ s r site

/-- Weight the ordinary sector by `w` and the one-source sector by one.
The weights on degree and spatial displacement inside each sector are unchanged. -/
@[expose] noncomputable def nativeJetWeightedCoupledLatticeNorm (w : ℝ) (U : Pair) : ℝ :=
  nativeJetLatticeRealNorm (1 : Fin 2).val (f 1) T κ ρ s r (dirs 1) site (U 1) +
    w * nativeJetLatticeRealNorm (0 : Fin 2).val (f 0) T κ ρ s r (dirs 0) site (U 0)

/-- The ordinary-weighted comparison mass is equivalent to the original
coupled mass, with lower constant one and upper constant `w`. -/
theorem nativeJetWeightedCoupledLatticeNorm_bounds
    {w : ℝ} (hw : 1 ≤ w) (U : Pair) :
    mass U ≤ nativeJetWeightedCoupledLatticeNorm f dirs T κ ρ s r site w U ∧
      nativeJetWeightedCoupledLatticeNorm f dirs T κ ρ s r site w U ≤ w * mass U := by
  unfold nativeJetCoupledLatticeNorm nativeJetWeightedCoupledLatticeNorm
  rw [Fin.sum_univ_two]
  let O := nativeJetLatticeRealNorm (0 : Fin 2).val (f 0) T κ ρ s r (dirs 0) site (U 0)
  let S := nativeJetLatticeRealNorm (1 : Fin 2).val (f 1) T κ ρ s r (dirs 1) site (U 1)
  change O + S ≤ S + w*O ∧ S + w*O ≤ w*(O+S)
  have hO : 0 ≤ O := nativeJetLatticeRealNorm_nonneg _ _ _ _ _ _ _ _ _ _
  have hS : 0 ≤ S := nativeJetLatticeRealNorm_nonneg _ _ _ _ _ _ _ _ _ _
  have ho := mul_le_mul_of_nonneg_right hw hO
  have hs := mul_le_mul_of_nonneg_right hw hS
  rw [one_mul] at ho hs
  constructor
  · rw [add_comm O S]
    exact add_le_add le_rfl ho
  · rw [mul_add, add_comm (w*O) (w*S)]
    exact add_le_add hs le_rfl

/-- A coupled difference bound can be supplied to either sector of
the joint lattice prefix induction. -/
theorem nativeJetLatticeRealNorm_le_coupled (U : Pair) (m : Fin 2) :
    nativeJetLatticeRealNorm m.val (f m) T κ ρ s r (dirs m) site (U m) ≤ mass U := by
  unfold nativeJetCoupledLatticeNorm
  exact Finset.single_le_sum
    (fun n _ => nativeJetLatticeRealNorm_nonneg n.val (f n) T κ ρ s r (dirs n) site (U n))
    (Finset.mem_univ m)

private theorem coupled_add_le (U V : Pair) : mass (U + V) ≤ mass U + mass V := by
  unfold nativeJetCoupledLatticeNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro m _
  simpa only [Pi.add_apply, sub_zero, add_sub_cancel_right] using
    nativeJetLatticeRealNorm_sub_le m.val (f m) T κ ρ s r (dirs m) site
      (U m + V m) (V m) 0

/-- Sum signed component differences after the carry, unary and connected
terms have been put on the same outgoing lattice addresses. -/
theorem nativeJetCoupledLatticeShell_sub_le_of_componentBounds
    (carry unary connected carry' unary' connected' : Pair)
    {c u b : ℝ}
    (hcarry : mass (carry - carry') ≤ c)
    (hunary : mass (unary - unary') ≤ u)
    (hconnected : mass (connected - connected') ≤ b) :
    mass ((carry + unary + connected) - (carry' + unary' + connected')) ≤ c + u + b := by
  rw [show (carry + unary + connected) - (carry' + unary' + connected') =
    (carry - carry') + (unary - unary') + (connected - connected') by abel]
  refine (coupled_add_le f dirs T κ ρ s r site _ _).trans ?_
  exact add_le_add ((coupled_add_le f dirs T κ ρ s r site _ _).trans
    (add_le_add hcarry hunary)) hconnected

/-- Assemble the trimmed signed carry, unary and connected contributions,
in the sum of the two lattice norms. The activity `E` prices the first input, and `Epair` prices both inputs
for the difference estimate. The unary and connected
hypotheses are component budgets after a trim of cost `cT`. -/
theorem nativeJetCoupledLatticeShell_of_componentBounds
    (carry unary connected carry' unary' connected' : Pair)
    {Γ cT θ M Δ E Epair x Q : ℝ} (hcT : 0 ≤ cT) (hθ : 0 ≤ θ)
    (hE₀ : 0 ≤ E) (hE : E ≤ M + Q*x)
    (hcarry : mass carry ≤ (3/5)*M)
    (hunary : mass unary ≤ cT * (64*Γ/ρ^2)*M)
    (hconnected : mass connected ≤ cT * (8*θ*E^2))
    (hcarryDiff : mass (carry - carry') ≤ (3/5)*Δ)
    (hunaryDiff : mass (unary - unary') ≤ cT * (64*Γ/ρ^2)*Δ)
    (hconnectedDiff : mass (connected - connected') ≤ cT * (32*θ*Epair*Δ)) :
    let rate := 3/5 + cT * (64*Γ/ρ^2)
    let K := 8*cT*θ
    mass (carry + unary + connected) ≤ rate*M + K*(M+Q*x)^2 ∧
    mass ((carry + unary + connected) - (carry' + unary' + connected')) ≤
      (rate + 32*cT*θ*Epair)*Δ := by
  intro rate K
  have hadd (U V W : Pair) : mass (U + V + W) ≤ mass U + mass V + mass W := by
    have h₁ := coupled_add_le f dirs T κ ρ s r site (U+V) W
    have h₂ := coupled_add_le f dirs T κ ρ s r site U V
    exact h₁.trans (add_le_add h₂ (le_refl (mass W)))
  constructor
  · have hsq := pow_le_pow_left₀ hE₀ hE 2
    have hnonlinear : cT * (8*θ*E^2) ≤ K*(M+Q*x)^2 := by
      calc
        _ = K*E^2 := by dsimp [K]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by dsimp [K]; positivity)
    calc
      _ ≤ mass carry + mass unary + mass connected := hadd _ _ _
      _ ≤ (3/5)*M + cT * (64*Γ/ρ^2)*M + K*(M+Q*x)^2 :=
        add_le_add (add_le_add hcarry hunary) (hconnected.trans hnonlinear)
      _ = _ := by dsimp [rate]; ring
  · refine (nativeJetCoupledLatticeShell_sub_le_of_componentBounds f dirs T κ ρ s r site
      carry unary connected carry' unary' connected' hcarryDiff hunaryDiff
      hconnectedDiff).trans_eq ?_
    dsimp [rate]
    ring

end

/-- The actual field-division carry on the two irrelevant families in
the next lattice norm. Applies to signed differences by taking the
incoming family to be the difference and using the two additive maps. -/
theorem nativeJetCoupledLatticeCarry_le
    {I : Fin 2 → Type*} (f : ∀ m, I m → ℕ)
    (dirs : ∀ m i, Fin (f m i) → List (Fin 2))
    (T κ ρ r : ℝ) (site : ℤ × ℤ → ℝ × ℝ) (hT : 0 < T) (hr : 0 < r) (hκ : 0 ≤ κ)
    (hρ : 0 ≤ ρ) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 17/16)
    (hf : ∀ m l, Even (f m l))
    (hirr : ∀ m l, 3 ≤ f m l / 2 + (ordinaryJetOrder (dirs m l) + Fin.val m))
    (hslots : ∀ m l, Nonempty (Fin (f m l) ⊕ Fin (Fin.val m)))
    (U : NativeJetLatticePair f dirs T κ ρ r r site) :
    let carry (m : Fin 2) := nativeJetLattice_halfSpatial (f m) T κ ρ (r/2) r
      (dirs m) site hT hr hκ (hslots m)
      (nativeJetLatticeCarry (f m) T κ ρ r (dirs m) site (hf m) (hirr m) hρ hr ζ hζ (U m))
    nativeJetCoupledLatticeNorm f dirs T κ ρ (r/2) (r/2) site carry ≤
      (3/5)*nativeJetCoupledLatticeNorm f dirs T κ ρ r r site U := by
  intro carry
  letI : Fact (0 < r*T) := ⟨mul_pos hr hT⟩
  simp only [nativeJetCoupledLatticeNorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun m _ =>
    (nativeJetLattice_halfSpatial_norm_le (f m) T κ ρ (r/2) r (dirs m) site hT hr hκ
      (hslots m) _).trans
      (nativeJetLatticeCarry_norm_le (f m) T κ ρ r (dirs m) site (hf m) (hirr m)
        hρ hr ζ hζ (U m))

/-- The choice of degree weight and disc for the assembled irrelevant
step is made before the depth. Here `Q` prices the guarded quartic in
degree-weighted units. -/
theorem exists_coupledLatticeShell_disc
    {Γ cT θ d₀ A Q : ℝ} (hΓ : 0 ≤ Γ) (hcT : 0 ≤ cT) (hθ : 0 < θ)
    (hd₀ : 0 < d₀) (hA : 0 < A) (hQ : 0 ≤ Q) :
    ∃ ρ > (0 : ℝ), 256*Real.sqrt Γ ≤ ρ ∧
      let rate := 3/5 + cT*(64*Γ/ρ^2)
      let K := 8*cT*θ
      rate < 1 ∧ ∃ d > (0 : ℝ), d ≤ d₀ ∧
        ∀ x M : ℝ, 0 ≤ x → x ≤ d → 0 ≤ M → M ≤ A*x →
          rate*M + K*(M+Q*x)^2 ≤ A*x ∧
          θ*(2*(M+Q*x)) ≤ 1/2 ∧ 2*(M+Q*x) ≤ 1/17 := by
  obtain ⟨ρ, hρ, hdegree, hunary⟩ := exists_labelledUnary_trim_degreeWeight Γ cT hΓ hcT
  refine ⟨ρ, hρ, hdegree, ?_⟩
  dsimp only
  have hlinear : 3/5 + cT*(64*Γ/ρ^2) ≤ (17/20 : ℝ) := by linarith
  refine ⟨hlinear.trans_lt (by norm_num), ?_⟩
  obtain ⟨d, hd, hcap, H⟩ := selectedOrdinarySplitMass_disc (c := 17/20) hd₀
    (by norm_num) (by norm_num) (show 0 ≤ 8*cT*θ by positivity)
    (show 0 < 2*θ by positivity) hA hQ
  refine ⟨d, hd, hcap, fun x M hx hxd hM hMx => ?_⟩
  obtain ⟨hstep, hsmall, hkin⟩ := H x M hx hxd hM hMx
  exact ⟨(add_le_add (mul_le_mul_of_nonneg_right hlinear hM) (le_refl _)).trans hstep,
    by linarith only [hsmall], hkin⟩

/-- Connected rows with exactly one source endpoint need smallness
only in the ordinary input. The source endpoint can be a unit contact
or a signed difference of source inputs. Summing one marked slot
gives a bound linear in its mass. -/
theorem nativeJetMarkedNonlinear_sum_le_of_rowBounds
    {I J : Type*} (e : I → ℝ≥0∞) (u : J → ℝ≥0∞) (θ : ℝ≥0∞)
    (hsmall : θ * (∑' i, e i) ≤ 1/2)
    (M : (n : ℕ) → (Fin (n+2) → I ⊕ J) → ℝ≥0∞)
    (hM : ∀ n p, M n p ≤ 4 * (θ^(n+1) * ∑ l : Fin (n+2), ∏ k,
      if k = l then Sum.elim (fun _ => 0) u (p k) else Sum.elim e (fun _ => 0) (p k))) :
    (∑' n, ∑' p, M n p) ≤ 32 * θ * (∑' i, e i) * (∑' i, u i) := by
  let ordinary : I ⊕ J → ℝ≥0∞ := Sum.elim e (fun _ => 0)
  let marked : I ⊕ J → ℝ≥0∞ := Sum.elim (fun _ => 0) u
  have hOrd : (∑' i, ordinary i) = ∑' i, e i := by
    rw [Summable.tsum_sum (f := ordinary) ENNReal.summable ENNReal.summable]
    simp [ordinary]
  have hMark : (∑' i, marked i) = ∑' i, u i := by
    rw [Summable.tsum_sum (f := marked) ENNReal.summable ENNReal.summable]
    simp [marked]
  let row (n : ℕ) (p : Fin (n+2) → I ⊕ J) :=
    θ^(n+1) * ∑ l : Fin (n+2), ∏ k, if k = l then marked (p k) else ordinary (p k)
  have hs : θ * (∑' i, ordinary i) ≤ 1/2 := hOrd.symm ▸ hsmall
  have H := labelledNonlinearDifference_sum_le_of_envelope ordinary marked θ hs row
    (fun _ _ => le_rfl)
  rw [hOrd, hMark] at H
  calc
    _ ≤ ∑' n, ∑' p, 4 * row n p :=
      ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum (hM n)
    _ = 4 * ∑' n, ∑' p, row n p := by simp only [ENNReal.tsum_mul_left]
    _ ≤ 4 * (8 * θ * (∑' i, e i) * (∑' i, u i)) := mul_le_mul' le_rfl H
    _ = (4*8) * θ * (∑' i, e i) * (∑' i, u i) := by ac_rfl
    _ = _ := by norm_num

end TiltedIsing.Impl.Reference.Packet7R1
