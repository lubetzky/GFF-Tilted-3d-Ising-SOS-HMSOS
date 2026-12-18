-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryIncomingWordPrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryBranchWordPrice

/-! # Ordinary prepared branch budgets on the actual incoming table -/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The ordinary prepared invariant supplies the word price and the
atomic carry of the next branch table. The bound uses the same degree
weight before and after the step and is uniform in the depth. -/
theorem selectedFiniteWindowOrdinaryTrimBranchMass_le_of_preparedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ (θ Γ κ₀ : ℝ) (C : ℝ≥0∞), 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ C < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ) (κ ρ : ℝ) (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
        (B A : ℝ≥0∞) (v : ∀ y : SectorWord 0, VM y.1 0),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius w.D / 2*L
      let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
      let U := finiteWindowOrdinaryAsPlaneWords v
      0 < κ → κ ≤ κ₀ → 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ‖zAt w g j‖ ≤ 1/2 → 1 ≤ R*L → 1 < R*T → ‖(1+zAt w g (j+1))⁻¹‖ ≤ 201/200 →
      B < ⊤ → A < ⊤ → FiniteWindowOrdinaryPreparedRows w g J κ ρ j B A v →
      (∀ r (p : FiniteWindowGroupedCutIndex r), IsFiniteMeasure
        (finiteWindowGroupedCutMeasure w g j U Fin.elim0 Fin.elim0 p.1 p.2).variation) →
      ENNReal.ofReal θ * (2 * (B+A)) ≤ (2 : ℝ≥0∞)⁻¹ →
      finiteWindowGroupedOrdinaryTrimBranchMass w g j κ ρ U ≤
        (51/100 : ℝ≥0∞) * B + 32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
          (ENNReal.ofReal (16*Γ/ρ^2) * (B+A) + C * ENNReal.ofReal θ * (2 * (B+A))^2) := by
  classical
  obtain ⟨θ,Γ,κ₀,C,hθ,hΓ,hκ₀,hC,H⟩ :=
    selectedFiniteWindowOrdinaryTrimBranchMass_le_of_wordPrice_and_atomicContacts P
  refine ⟨θ,Γ,κ₀,C,hθ,hΓ,hκ₀,hC,?_⟩
  intro i g j L hL N κ ρ J B A v w R T ht U
    hκ hCap hρ hReserve hz hSize hRT hDiv hB hA hv hFin hSmall
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let : Fact (0 < T) := ht
  let hrt : Fact (0 < R*T) := ⟨mul_pos hR ht.out⟩
  let : Fact (0 < R*T) := hrt
  have hRT' : 0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius w.D/2*w.L) := hrt.out
  let M := torusReceivingWordMass T κ j U
  obtain ⟨hM,hE⟩ := finiteWindowOrdinary_wordEnvelope_of_preparedRows w g J κ ρ hρ j hB hA v hv
  let d (y : SectorWord 0) := selectedPlaneDirections ∘ y.2.1
  let irr (y : SectorWord 0) := 3 ≤ y.1/2 + ordinaryJetOrder (d y)
  let s (x : SelectedScalarInputWord) : SectorWord 0 := ⟨x.1.val,x.2,Fin.elim0⟩
  have hInj : Function.Injective s := by
    rintro ⟨⟨f,hf⟩,β⟩ ⟨⟨k,hk⟩,γ⟩ h
    have hfk : f = k := congrArg Sigma.fst h
    subst k
    have hβ : β = γ := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    subst γ
    rfl
  let alloc : Fin 0 → Fin 1 := Fin.elim0
  let src := finiteWindowAllocationDegree alloc 0
  have hsrc : src = 0 := Fintype.card_of_isEmpty
  let col (l : Fin src) : Fin 3 := Fin.elim0 ((finiteWindowAllocationSlots alloc).symm ⟨0,l⟩)
  have hAtom' (x : SelectedScalarInputWord) (m : ℕ) (c : Fin m → Fin 3) (hm : m = 0)
      (hx : ¬ irr (s x)) : ∃ z, U x.1.val m x.2 c = VectorMeasure.dirac 0 z := by
    subst m
    have hc : c = Fin.elim0 := Subsingleton.elim _ _
    subst c
    exact ⟨_,hv.2.2.2.1 (s x) hx⟩
  have hTerm (x : SelectedScalarInputWord) (m : ℕ) (c : Fin m → Fin 3) (hm : m = 0) :
      nativeJetMass T κ ρ R R (d (s x)) (U x.1.val m x.2 c) =
        nativeJetMass T κ ρ R R (d (s x)) (v (s x)) := by
    subst m
    have hc : c = Fin.elim0 := Subsingleton.elim _ _
    subst c
    rfl
  have hMaskTerm (x : SelectedScalarInputWord) (m : ℕ) (c : Fin m → Fin 3) (hm : m = 0) :
      nativeJetMass T κ ρ R R (d (s x)) (if irr (s x) then U x.1.val m x.2 c else 0) =
        nativeJetMass T κ ρ R R (d (s x)) (if irr (s x) then v (s x) else 0) := by
    by_cases hx : irr (s x)
    · simpa only [if_pos hx] using hTerm x m c hm
    · simp only [if_neg hx, nativeJetMass, VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero]
  have hMaskMass : (∑' x : SelectedScalarInputWord, nativeJetMass T κ ρ R R (d (s x))
      (if irr (s x) then U x.1.val src x.2 col else 0)) ≤ B := by
    simp_rw [hMaskTerm _ src col hsrc]
    let price (y : SectorWord 0) := nativeJetMass T κ ρ R R (d y) (if irr y then v y else 0)
    refine (ENNReal.tsum_comp_le_tsum_of_injective hInj price).trans ?_
    simpa only [nativeJetFamilyMassAt, dite_eq_left hRT', nativeJetFamilyMass, price, irr, d] using hv.2.1
  have hMass : (∑' x : SelectedScalarInputWord, nativeJetMass T κ ρ R R (d (s x))
      (U x.1.val src x.2 col)) ≤ B+A := by
    simp_rw [hTerm _ src col hsrc]
    let price (y : SectorWord 0) := nativeJetMass T κ ρ R R (d y) (v y)
    refine (ENNReal.tsum_comp_le_tsum_of_injective hInj price).trans ?_
    simpa only [nativeJetFamilyMassAt, dite_eq_left hRT', nativeJetFamilyMass, price, d] using hv.1
  have h := H i g j L hL N κ ρ U M hκ hCap hρ hReserve hz hSize hRT hDiv hM
    (fun _ => le_rfl) (fun x => hAtom' x src col hsrc) hFin
    ((mul_le_mul' le_rfl hE).trans hSmall)
  refine h.trans ?_
  exact add_le_add (mul_le_mul' le_rfl hMaskMass) (mul_le_mul' le_rfl
    (add_le_add (mul_le_mul' le_rfl hMass) (mul_le_mul' le_rfl (pow_le_pow_left' hE 2))))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
