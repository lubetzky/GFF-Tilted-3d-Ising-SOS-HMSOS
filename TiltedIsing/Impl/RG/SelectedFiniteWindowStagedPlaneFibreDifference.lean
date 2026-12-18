-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedPlaneFibreMass
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Signed difference estimates after regrouping the outgoing plane rows -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters

/-- Signed grouping is bounded in the plane mass on the difference of
two aligned families. The measures are determined by their setwise sums. -/
theorem finiteWindowPreparedPlaneFibreMass_sub_le_of_gradedRows
    {I : Type*} [Countable I] {m : ℕ} (κ ρ R : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (p : I → SectorWord m) (hp : ∀ i, 0 < (p i).1)
    (d : ∀ i, Fin (p i).1 → List (Fin 2)) (U V : ∀ i, VM (p i).1 m)
    (hd : ∀ i, ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) = ordinaryJetOrder (d i))
    (u v : ∀ q : SectorWord m, VM q.1 m) :
    let test (Y : ∀ i, VM (p i).1 m) (q : SectorWord m) (E : Set (Pos q.1 m)) (i : p ⁻¹' {q}) :=
      (cast (congrArg (fun y : SectorWord m => VM y.1 m) i.property) (Y i.val)) E
    let M := nativeJetPlaneFamilyMass (fun i => (p i).1) κ ρ R R d (U-V)
    M < ⊤ →
    (∀ q E, MeasurableSet E → HasSum (test U q E) (u q E)) →
    (∀ q E, MeasurableSet E → HasSum (test V q E) (v q E)) →
    nativeJetPlaneFamilyMass (fun q : SectorWord m => q.1) κ ρ R R
      (fun q => selectedPlaneDirections ∘ q.2.1) (u-v) ≤ M := by
  intro test M hM hU hV
  obtain ⟨w,hW,hMass⟩ := finiteWindowPreparedPlaneFibreMass_of_gradedRows
    κ ρ R hκ hρ hR p hp d (U-V) hd hM
  have hEq : w = u-v := by
    funext q
    apply VectorMeasure.ext
    intro E hE
    apply (hW q E hE).unique
    have hRead := (hU q E hE).sub (hV q E hE)
    change HasSum _ (u q E-v q E) at hRead
    simp only [Pi.sub_apply, sub_apply]
    refine hRead.congr_fun fun i => ?_
    obtain ⟨i,hi⟩ := i
    change p i = q at hi
    subst q
    rfl
  simpa only [hEq] using hMass

/-- Both plane recurrences restore the same contact atoms. At the outgoing
table the entire signed defect is bounded by the difference of their Taylor
branches at the common outgoing divisor. -/
theorem StagedOrdinaryGroupedPlaneStep.differenceMass_le_of_branchMass
    (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (U V : SelectedPlaneWords) (a : NativePositionLocalLabel 0 → ℂ)
    (u v : ∀ q : SectorWord 0, VM q.1 0)
    (hU : StagedOrdinaryGroupedPlaneStep D z ζ j U a u)
    (hV : StagedOrdinaryGroupedPlaneStep D z ζ j V a v) :
    let R := stagedScale j / 2
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let trim (p : I) := (K p).trim
      (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
    let Y (W : SelectedPlaneWords) (p : I) :=
      finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) W p.2
    let branch (W : SelectedPlaneWords) :=
      nativePositionTrimFamily trim nativePositionTrimGeometryP ζ (Y W)
    let M := nativeJetPlaneFamilyMass (fun p : NativePositionTrimFamilyLabel trim => (K p.1).degree)
      κ ρ R R (fun p => (trim p.1).directions p.2) (branch U-branch V)
    M < ⊤ →
    nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ
      (stagedScale (j+1)) (stagedScale (j+1)) (fun q => selectedPlaneDirections ∘ q.2.1) (u-v) ≤ M := by
  intro R I K trim Y branch M hM
  let labels := nativePositionLocalWordLabels
  let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
  let f : S → ℕ := Sum.elim (fun p => (K p.1).degree) (labels.degree 0)
  let col : ∀ p : S, Fin (f p) → Bool × Bool
    | .inl p => (K p.1).colors
    | .inr l => labels.colors 0 l
  let d : ∀ p : S, Fin (f p) → List (Fin 2)
    | .inl p => (trim p.1).directions p.2
    | .inr l => labels.directions 0 l
  let hd : ∀ (p : S) (l : Fin (f p)), (d p l).length ≤ 2 := fun p l => by
    rcases p with ⟨p,t⟩ | p
    · exact receiverCap (trim p) (fun k => selectedPlaneDirections_length_le_two
        ((p.2.1 ((K p).pick (.inr (.inr k))).1).2 ((K p).pick (.inr (.inr k))).2)) t l
    · exact nativePositionLocalWordLabels_directions_length_le_two 0 p l
  let tag (b : S) : SectorWord 0 :=
    ⟨f b, (fun l => (col b l, receiverJet (d b l) (hd b l))), Fin.elim0⟩
  let row (W : SelectedPlaneWords) : ∀ p : S, VM (f p) 0
    | .inl b => branch W b
    | .inr l => VectorMeasure.dirac 0 (a l)
  have hf (p : S) : 0 < f p :=
    Sum.rec (fun p => (K p.1).degree_pos) (labels.positive 0) p
  have hOrder (p : S) : ordinaryJetOrder (selectedPlaneDirections ∘ (tag p).2.1) = ordinaryJetOrder (d p) :=
    Finset.sum_congr rfl fun l _ =>
      (List.perm_iff_count.mpr (receiverJet_counts (col p l) (d p l) (hd p l))).length_eq
  have hMass : nativeJetPlaneFamilyMass f κ ρ R R d (row U-row V) = M := by
    unfold M nativeJetPlaneFamilyMass
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    have hz (p : NativePositionLocalLabel 0) : (row U-row V) (.inr p) = 0 := by
      simp only [Pi.sub_apply, row, sub_self]
    simp only [hz,VectorMeasure.variation_zero,lintegral_zero_measure,mul_zero,tsum_zero,add_zero]
    rfl
  rw [stagedScale_succ]
  refine (finiteWindowPreparedPlaneFibreMass_sub_le_of_gradedRows κ ρ R hκ hρ
    (half_pos (stagedScale_pos j)) tag hf d (row U) (row V) hOrder u v
    (hMass.trans_lt hM) hU hV).trans_eq hMass

/-- Finite plane mass pays the total unweighted variation on each receiving
fibre, since the degree and derivative order fix one positive weight there. -/
theorem finiteWindowPlaneFibre_variation_sum_lt_top_of_mass
    {I : Type*} {m : ℕ} (κ ρ R : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (p : I → SectorWord m) (hp : ∀ i, 0 < (p i).1)
    (d : ∀ i, Fin (p i).1 → List (Fin 2)) (row : ∀ i, VM (p i).1 m)
    (hd : ∀ i, ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) = ordinaryJetOrder (d i))
    (hMass : nativeJetPlaneFamilyMass (fun i => (p i).1) κ ρ R R d row < ⊤) (q : SectorWord m) :
    (∑' i : p ⁻¹' {q},
      (cast (congrArg (fun y : SectorWord m => VM y.1 m) i.property) (row i.val)).variation univ) < ⊤ := by
  let weight (q : SectorWord m) := ENNReal.ofReal
    (ρ^q.1*(Real.sqrt R)^q.1*R^(ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1)+m)/R^2)
  let cost (i : I) := ENNReal.ofReal
    (ρ^(p i).1*(Real.sqrt R)^(p i).1*R^(ordinaryJetOrder (d i)+m)/R^2) *
      ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(row i).variation
  have hTerm (q : SectorWord m) (i : p ⁻¹' {q}) :
      weight q * (cast (congrArg (fun y : SectorWord m => VM y.1 m) i.property) (row i.val)).variation univ ≤
        cost i.val := by
    rcases i with ⟨i,e⟩
    change p i = q at e
    subst q
    let : Nonempty (Slots (p i).1 m) := ⟨.inl ⟨0,hp i⟩⟩
    unfold weight cost
    rw [hd]
    apply mul_le_mul' le_rfl
    rw [← lintegral_one]
    exact lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ (R • x)
  have hSum : weight q * (∑' i : p ⁻¹' {q},
      (cast (congrArg (fun y : SectorWord m => VM y.1 m) i.property) (row i.val)).variation univ) < ⊤ := by
    rw [← ENNReal.tsum_mul_left]
    exact ((ENNReal.tsum_le_tsum (hTerm q)).trans
      (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective cost)).trans_lt hMass
  have hWeight : 0 < weight q := by
    dsimp only [weight]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  exact ENNReal.lt_top_of_mul_ne_top_right hSum.ne hWeight.ne'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
