-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneContactsNeutral
public import TiltedIsing.Impl.Reference.PositionOrdinaryContactIdentification
public import TiltedIsing.Impl.Reference.PositionPlaneKineticSplit
public import TiltedIsing.Impl.Reference.PositionPlaneTrack
import TiltedIsing.Impl.Reference.PlaneHistoryIntegrable
import Mathlib.Tactic

/-! # Flavour charge of the signed ordinary quadratic contacts -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 GMT20Parameters

private theorem quadraticContactAmplitudeP_eq_zero_of_charge
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (tr : NativePositionTrim f 0 dirs)
    (D : AdaptedInfraredCutoffData) (raw : Fin f → Bool × Bool) (ζ : ℂ)
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (β : Fin 2 → Bool × Bool) (slope : Option (Fin 2 × Fin 2))
    (hRaw : PlaneFlavourNeutral D raw ∨ μ = 0) (hβ : ¬ PlaneFlavourNeutral D β) :
    nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP raw ζ μ (.inl (β, slope)) = 0 := by
  rcases hRaw with hRaw | rfl
  · by_cases hf : f = 2
    · subst f
      have hSwap : PlaneFlavourNeutral D (fun k => raw (Equiv.swap 0 1 k)) := by
        unfold PlaneFlavourNeutral at *
        exact (Equiv.sum_comp (Equiv.swap (0 : Fin 2) 1)
          (fun k => referenceFlavorCharge (labelOfColour D (raw k)))).trans hRaw
      have h₁ : raw ≠ β := fun h => hβ (h ▸ hRaw)
      have h₂ : (fun k => raw (Equiv.swap 0 1 k)) ≠ β := fun h => hβ (h ▸ hSwap)
      unfold nativePositionContactAmplitude
      rw [dite_eq_left (show (2 : ℕ) = nativePositionLocalWordLabels.degree 0 (.inl (β, slope)) from rfl)]
      change ζ⁻¹ ^ (2 / 2 : ℕ) * (((tr.contactAmplitudes nativePositionTrimGeometryP μ).map fun (d,a) =>
        nativePositionQuadraticContactSign raw β d (nativePositionQuadraticContactDirs slope) * a).sum) = 0
      have hSign d : nativePositionQuadraticContactSign raw β d
          (nativePositionQuadraticContactDirs slope) = 0 := by
        simp [nativePositionQuadraticContactSign, h₁, h₂]
      simp only [hSign, zero_mul]
      induction tr.contactAmplitudes nativePositionTrimGeometryP μ with
      | nil => simp
      | cons hd tl ih => simpa only [List.map_cons, List.sum_cons, zero_add] using ih
    · have hn : f ≠ nativePositionLocalWordLabels.degree 0 (.inl (β, slope)) := hf
      simp only [nativePositionContactAmplitude, dite_eq_right hn]
  · have h := nativePositionQuadraticContactAmplitudeP_smul tr raw ζ 0
      (0 : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) β slope
    simp only [zero_smul, Complex.ofReal_zero, zero_mul] at h
    exact h

/-- The non-neutral ordinary quadratic labels vanish after kinetic
subtraction if the incoming plane rows are neutral and the placed
histories have finite mass. -/
theorem nativePositionPlaneOrdinaryContact_sub_eq_prescribed_of_not_neutral
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (U : NativePositionWords labels) [∀ m i, IsFiniteMeasure (U m i).variation]
    (hU : ∀ i, PlaneFlavourNeutral D (labels.colors 0 i) ∨ U 0 i = 0)
    (hMass : ∀ (r : ℕ) (p : NativePositionShellTuple I 0 r)
      (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i))),
      (∀ i, PlaneFlavourNeutral D (labels.colors _ (p i))) →
      ¬ PlaneFlavourNeutral D K.colors →
      PlaneHistoryMass D g j K 0 (fun i => labels.directions _ (p i)) (fun i => U _ (p i))
        (((r + 1 : ℕ) : ℂ)⁻¹ * (r.factorial : ℂ)⁻¹ *
          ∏ i, (1 : ℂ) ^ (labels.degree _ (p i) / 2)))
    (β : Fin 2 → Bool × Bool) (slope : Option (Fin 2 × Fin 2))
    (hβ : ¬ PlaneFlavourNeutral D β) :
    nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
      nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1))
      U 0 (.inl (β, slope)) - nativePositionKineticContacts D g (j+1) 0 (.inl (β, slope)) =
        nativePositionPrescribedContacts D g w (j+1) 0 (.inl (β, slope)) := by
  classical
  have hKinetic :
      nativePositionKineticContacts D g (j+1) 0 (.inl (β, slope)) = 0 := by
    cases slope with
    | none => rfl
    | some p =>
      obtain ⟨field, axis⟩ := p
      change (if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1 then _ else 0) = 0
      rw [ite_eq_right]
      rintro ⟨_, h⟩
      exact hβ (h.symm ▸ planeFlavourNeutral_localPairColors D (β 0).1)
  change _ - _ = nativePositionPrescribedOrdinaryContacts D g (j+1) (.inl (β, slope))
  rw [hKinetic, sub_zero, show nativePositionPrescribedOrdinaryContacts D g (j+1)
      (.inl (β, slope)) = 0 from rfl]
  unfold nativePositionShellTaylorContacts
  simp only [ite_true, one_pow, one_smul]
  have hCarry (i : I 0) :
      nativePositionContactAmplitude (m := 0) (nativePositionCarryTrim labels i)
        nativePositionTrimGeometryP (labels.colors 0 i) (nativeDivisor D g (j+1))
        (U 0 i) (.inl (β, slope)) = 0 :=
    quadraticContactAmplitudeP_eq_zero_of_charge _ D _ _ _ _ _ (hU i) hβ
  have hWick (r : ℕ) (p : NativePositionShellTuple I 0 r)
      (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i))) :
      PlaneFlavourNeutral D K.colors ∨
        K.coefficient (nativePositionShellGeometryP D g j) 0 (fun i => labels.directions _ (p i))
          nativePositionTupleSource (fun i => U _ (p i)) (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹ = 0 := by
    by_cases hK : PlaneFlavourNeutral D K.colors
    · exact Or.inl hK
    · right
      by_cases hall : ∀ i, PlaneFlavourNeutral D (labels.colors _ (p i))
      · exact K.coefficient_eq_zero_of_not_neutral D g j hz 0 _ _ _ _ _ hall hK
          (hMass r p K hall hK)
      · obtain ⟨v, hv⟩ := not_forall.mp hall
        have hSector : nativePositionTupleSector 0 v = 0 := by
          cases v using Fin.cases <;> rfl
        have hNeutralOrZero :
            PlaneFlavourNeutral D (labels.colors _ (p v)) ∨ U _ (p v) = 0 := by
          generalize p v = l
          revert l
          rw [hSector]
          exact hU
        exact K.coefficient_eq_zero_of_exists_zero D g j 0 _ _ _ _ _ v
          (hNeutralOrZero.resolve_left hv)
  have hSector (r : ℕ) (v : Fin (r+1)) : nativePositionTupleSector 0 v = 0 := by
    cases v using Fin.cases <;> rfl
  simp only [hSector, ite_true, hCarry, quadraticContactAmplitudeP_eq_zero_of_charge
    _ D _ _ _ β slope (hWick _ _ _) hβ, tsum_zero, add_zero]

/-- A neutral quadratic pair is either the canonical chirality pair
or is the same pair in the reversed colour order. -/
theorem nativePositionNeutralQuadraticColors_canonical_or_reversed
    (D : AdaptedInfraredCutoffData) (β : Fin 2 → Bool × Bool)
    (h : PlaneFlavourNeutral D β) :
    β = nativePositionLocalPairColors (β 0).1 ∨
      nativePositionLocalColorIndex (β 1) < nativePositionLocalColorIndex (β 0) := by
  have hCharge : Function.Injective referenceFlavorCharge := by
    change ∀ a b : Fin 4, referenceFlavorCharge a = referenceFlavorCharge b → a = b
    decide
  have hColour : Function.Injective (planeColourCharge D) :=
    hCharge.comp (Function.LeftInverse.injective (planeColourOfLabel_labelOfColour D))
  rcases h₀ : β 0 with ⟨c, p⟩
  have hsum : planeColourCharge D (β 0) + planeColourCharge D (β 1) = 0 := by
    unfold PlaneFlavourNeutral at h
    rw [Fin.sum_univ_two] at h
    exact h
  have h₁ : β 1 = (c, !p) := by
    apply hColour
    apply add_left_cancel (a := planeColourCharge D (β 0))
    rw [hsum, h₀]
    cases p
    · simpa only [Bool.not_false, add_comm] using (planeColourCharge_true_add_false D c).symm
    · exact (planeColourCharge_true_add_false D c).symm
  cases p
  · right
    rw [h₁]
    cases c <;> decide
  · left
    funext k
    fin_cases k
    · exact h₀
    · exact h₁

/-- For a neutral incoming family, the diagonal mass and slopes and
the canonical quartic determine all ordinary receiving contacts. -/
theorem nativePositionPlaneOrdinaryContacts_eq_prescribed_of_diagonal_and_quartic
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (U : NativePositionWords labels) [∀ m i, IsFiniteMeasure (U m i).variation]
    (hU : ∀ i, PlaneFlavourNeutral D (labels.colors 0 i) ∨ U 0 i = 0)
    (hMass : ∀ (r : ℕ) (p : NativePositionShellTuple I 0 r)
      (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i))),
      (∀ i, PlaneFlavourNeutral D (labels.colors _ (p i))) →
      ¬ PlaneFlavourNeutral D K.colors →
      PlaneHistoryMass D g j K 0 (fun i => labels.directions _ (p i)) (fun i => U _ (p i))
        (((r + 1 : ℕ) : ℂ)⁻¹ * (r.factorial : ℂ)⁻¹ *
          ∏ i, (1 : ℂ) ^ (labels.degree _ (p i) / 2))) :
    let agrees (lab : NativePositionLocalLabel 0) :=
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1))
        U 0 lab - nativePositionKineticContacts D g (j+1) 0 lab =
          nativePositionPrescribedContacts D g w (j+1) 0 lab
    (∀ (χ : Bool) (axis : Option (Fin 2)),
      agrees (.inl (nativePositionLocalPairColors χ, axis.map fun a => (1, a)))) →
    agrees (.inr nativePositionLocalQuarticColors) →
    ∀ lab, agrees lab := by
  intro agrees hDiagonal hQuartic lab
  rcases lab with ⟨β, slope⟩ | β
  · by_cases h : PlaneFlavourNeutral D β
    · rcases nativePositionNeutralQuadraticColors_canonical_or_reversed D β h with hβ | hRev
      · have hDiag (axis : Option (Fin 2)) :
            agrees (.inl (β, axis.map fun a => (1, a))) := by
          have he := hDiagonal (β 0).1 axis
          rw [← hβ] at he
          exact he
        rcases slope with _ | ⟨field, axis⟩
        · exact hDiag none
        · fin_cases field
          · exact nativePositionOrdinaryContact_sub_eq_prescribed_of_noncanonical labels _ _
              D g w (j+1) _ U β _ (Or.inr (Or.inl (by simp [nativePositionQuadraticContactDirs])))
          · exact hDiag (some axis)
      · exact nativePositionOrdinaryContact_sub_eq_prescribed_of_noncanonical labels _ _
          D g w (j+1) _ U β slope (Or.inl hRev)
    · exact nativePositionPlaneOrdinaryContact_sub_eq_prescribed_of_not_neutral labels D g w j
        hz U hU hMass β slope h
  · by_cases hβ : β = nativePositionLocalQuarticColors
    · simpa only [hβ] using hQuartic
    · exact nativePositionOrdinaryContact_sub_eq_prescribed_of_otherQuartic labels _ _
        D g w (j+1) _ U β hβ

/-- Ordinary flavour neutrality propagates on a finite guarded prefix
from a neutral seed whose represented plane masses are finite. -/
theorem selectedPositionPlaneTrack_neutral_zero_of_prefixMass_and_seed
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (J : ℕ),
      ∀ (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (seed : NativePositionWords base.2),
      let D := packet7C3SelectedChart P i
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let U := nativePositionPlaneTrack base D g w 0 seed
      let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      (∀ l, PlaneFlavourNeutral D (base.2.colors 0 l) ∨ seed 0 l = 0) →
      ∀ {κ ρ : ℝ}, 0 ≤ κ → κ ≤ κ₀ → 0 < ρ →
        (∀ j ≤ J, ‖nativeStepRatio D g j‖ ≤ 1/2) →
        (∀ j ≤ J, nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
          ((labels j).directions 0) (U j 0) < ⊤) →
        ∀ j ≤ J, ∀ l, PlaneFlavourNeutral D ((labels j).colors 0 l) ∨ U j 0 l = 0 := by
  obtain ⟨κ₀, hκ₀, hMass⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g w J base seed D labels U R hbase hSeed κ ρ hκ hcap hρ hz hU j
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hbase
  induction j with
  | zero => intro _; exact hSeed
  | succ j ih =>
    intro hj
    have hj' : j ≤ J := (Nat.le_succ _).trans hj
    let W₀ : NativePositionWords (labels j) := Fin.cases (U j 0) (fun _ _ => 0)
    have hW : PlaneRowsNeutral D (labels j) W₀ := by
      intro m l
      fin_cases m
      · exact ih hj' l
      · exact Or.inr rfl
    have hr : 0 < R j := by dsimp [R]; positivity
    have hWeight (m : Fin 2) (l : (nativePositionTrackLabels base j).1 m) :
        (∫⁻ y, referencePlanar_steinerWeight κ (R j • y) ∂(W₀ m l).variation) < ⊤ := by
      fin_cases m
      · have hf := hU j hj'
        rw [nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant] at hf
        exact nativePositionPlane_integral_lt_top_of_mass (labels j) κ ρ (R j) hρ hr 0 (U j) hf l
      · change (∫⁻ y, referencePlanar_steinerWeight κ (R j • y) ∂(0 : VectorMeasure _ ℂ).variation) < ⊤
        simp
    let _ (m : Fin 2) (l : (nativePositionTrackLabels base j).1 m) :
        Nonempty (Fin ((labels j).degree m l) ⊕ Fin m.val) :=
      ⟨.inl ⟨0, (labels j).positive m l⟩⟩
    let hFin (m : Fin 2) (l : (nativePositionTrackLabels base j).1 m) :
        IsFiniteMeasure (W₀ m l).variation := by
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ _).trans_lt
        (hWeight m l)
    have hNext := planeRowsNeutral_shellRowsP (labels j) D g w j (hz j hj') W₀
      (hfin := hFin) hW (by
        intro m r p K _ _
        let _ (v : Fin (r+1)) : IsFiniteMeasure (W₀ _ (p v)).variation := hFin _ (p v)
        exact hMass i g j (hz j hj') κ hκ hcap K 0 (fun v => (labels j).directions _ (p v))
          (fun v => hDirs j _ (p v)) (fun _ => inferInstance) (fun v => W₀ _ (p v)) _
          (fun v => hWeight _ (p v)))
    have he := nativePositionShellRowsP_zero_congr (labels j) nativePositionLocalWordLabels D g j
      W₀ (U j) (nativePositionPrescribedContacts D g w (j+1)) (fun _ => rfl)
    intro l
    have hh := hNext 0 l
    rw [show nativePositionShellRowsP (labels j) nativePositionLocalWordLabels D g j W₀
      (nativePositionPrescribedContacts D g w (j+1)) 0 l =
      nativePositionShellRowsP (labels j) nativePositionLocalWordLabels D g j (U j)
        (nativePositionPrescribedContacts D g w (j+1)) 0 l from congrFun he l] at hh
    have hRec : U (j+1) =
        nativePositionShellRowsP (labels j) nativePositionLocalWordLabels D g j (U j)
          (nativePositionPrescribedContacts D g w (j+1)) := by
      simp only [U, nativePositionPlaneTrack, Nat.zero_add]
      rfl
    rw [hRec]
    exact hh

end TiltedIsing.Impl.Reference.Packet7R1
