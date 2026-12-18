-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneSharedAtoms
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCutoffFibre
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Successor word limits under a common plane branch price -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 Packet7R1

private theorem stagedCutoffAtom_mass {f : ℕ} (hf : 0 < f) (κ R : ℝ) (a : ℂ) :
    (∫⁻ x : Pos f 0, referencePlanar_steinerWeight κ (R • x)
      ∂(VectorMeasure.dirac 0 a).variation) = ‖a‖ₑ := by
  letI : Nonempty (Slots f 0) := ⟨.inl ⟨0,hf⟩⟩
  let W (x : Pos f 0) := referencePlanar_steinerWeight κ (R • x)
  have hW : Measurable W :=
    (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul R)
  have hW₀ : W 0 = 1 := by
    change referencePlanar_steinerWeight κ (R • (0 : Pos f 0)) = 1
    rw [smul_zero]
    change ENNReal.ofReal (referenceUV_steinerWeight κ (Finset.univ.image
      (fun _ => (0 : ℝ × ℝ)))) = 1
    simp [referenceUV_steinerWeight, referenceUV_steinerLength_singleton, Finset.image_const]
  change (∫⁻ x, W x ∂(VectorMeasure.dirac 0 a).variation) = _
  rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _ hW, hW₀]
  simp [enorm_eq_nnnorm]

private theorem stagedCutoffAtom_sub {f : ℕ} (a b : ℂ) :
    VectorMeasure.dirac (0 : Pos f 0) a - VectorMeasure.dirac 0 b =
      VectorMeasure.dirac 0 (a - b) := by
  ext F hF
  by_cases h : (0 : Pos f 0) ∈ F
  · simp only [VectorMeasure.sub_apply, VectorMeasure.dirac_apply_of_mem hF h]
  · simp only [VectorMeasure.sub_apply, VectorMeasure.dirac_apply_of_notMem h, sub_zero]

private theorem fibre_price {I : Type*} (p : I → SectorWord 0) (κ ρ R : ℝ)
    (Y : ∀ i, VM (p i).1 0) (e : I → ℝ≥0∞)
    (h : ∀ i, nativePositionPlaneLabelMass κ ρ R (selectedPlaneDirections ∘ (p i).2.1) (Y i) ≤ e i)
    (q : SectorWord 0) (i : p ⁻¹' {q}) :
    nativePositionPlaneLabelMass κ ρ R (selectedPlaneDirections ∘ q.2.1)
      (cast (congrArg (fun w : SectorWord 0 => VM w.1 0) i.property) (Y i.val)) ≤ e i.val := by
  rcases i with ⟨i,hi⟩
  change p i = q at hi
  subst q
  exact h i

private theorem fibre_rowLimit {ι I : Type*} {l : Filter ι} (p : I → SectorWord 0) (κ R : ℝ)
    (A : ι → ∀ i, VM (p i).1 0) (B : ∀ i, VM (p i).1 0)
    (h : ∀ i, Tendsto (fun t => ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
      ∂(A t i - B i).variation) l (𝓝 0))
    (q : SectorWord 0) (i : p ⁻¹' {q}) :
    let move := cast (congrArg (fun w : SectorWord 0 => VM w.1 0) i.property)
    Tendsto (fun t => ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
      ∂(move (A t i.val) - move (B i.val)).variation) l (𝓝 0) := by
  rcases i with ⟨i,hi⟩
  change p i = q at hi
  subst q
  exact h i

/-- Construct the cutoff-free successor by grouping the limiting Taylor
branches and restored atoms in their original signed fibres. The output
includes the plane mass bound and the exact next-depth word variation. -/
theorem StagedOrdinaryGroupedPlaneStep.exists_wordLimit_of_branchPrice
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    (D : AdaptedInfraredCutoffData) (j : ℕ) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (z ζ : ι → ℂ) (z₀ ζ₀ : ℂ) (U : ι → SelectedPlaneWords) (V : SelectedPlaneWords)
    (a : ι → NativePositionLocalLabel 0 → ℂ) (a₀ : NativePositionLocalLabel 0 → ℂ)
    (u : ι → ∀ q : SectorWord 0, VM q.1 0) :
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let trim (p : I) := (K p).trim
      (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
    let Y (z : ℂ) (U : SelectedPlaneWords) (p : I) :=
      finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2
    let labels := nativePositionLocalWordLabels
    let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
    let f : S → ℕ := Sum.elim (fun p => (K p.1).degree) (labels.degree 0)
    let colors : ∀ p : S, Fin (f p) → Bool × Bool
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
    let p (b : S) : SectorWord 0 :=
      ⟨f b, (fun l => (colors b l, receiverJet (d b l) (hd b l))), Fin.elim0⟩
    let row (z ζ : ℂ) (U : SelectedPlaneWords) (a : NativePositionLocalLabel 0 → ℂ) :
        ∀ b : S, VM (f b) 0
      | .inl b => nativePositionTrimFamily trim nativePositionTrimGeometryP ζ (Y z U) b
      | .inr l => VectorMeasure.dirac 0 (a l)
    let R := stagedScale (j+1)
    let branch (t : ι) (b : NativePositionTrimFamilyLabel trim) := row (z t) (ζ t) (U t) (a t) (.inl b)
    let branch₀ (b : NativePositionTrimFamilyLabel trim) := row z₀ ζ₀ V a₀ (.inl b)
    (∀ᶠ t in l, StagedOrdinaryGroupedPlaneStep D (z t) (ζ t) j (U t) (a t) (u t)) →
    ∀ E : NativePositionTrimFamilyLabel trim → ℝ≥0∞, (∑' b, E b) < ⊤ →
    (∀ᶠ t in l, ∀ b, nativePositionPlaneLabelMass κ ρ R (d (.inl b)) (branch t b) ≤ E b) →
    (∀ b, nativePositionPlaneLabelMass κ ρ R (d (.inl b)) (branch₀ b) ≤ E b) →
    (∀ b, Tendsto (fun t => ∫⁻ y, referencePlanar_steinerWeight κ (R • y)
      ∂(branch t b - branch₀ b).variation) l (𝓝 0)) →
    (∀ lab, Tendsto (fun t => a t lab) l (𝓝 (a₀ lab))) →
    ∃ v : ∀ q : SectorWord 0, VM q.1 0,
      StagedOrdinaryGroupedPlaneStep D z₀ ζ₀ j V a₀ v ∧
      nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ R R
        (fun q => selectedPlaneDirections ∘ q.2.1) v < ⊤ ∧
      ∀ q : SelectedScalarInputWord,
        Tendsto (fun t => ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
          ∂(u t ⟨q.1.val,q.2,Fin.elim0⟩ - v ⟨q.1.val,q.2,Fin.elim0⟩).variation) l (𝓝 0) := by
  classical
  intro I K trim Y labels S f colors d hd p row R branch branch₀ hStep E hE hBranch hBranch₀ hLim hAtom
  have hf (b : S) : 0 < (p b).1 :=
    Sum.rec (fun b => (K b.1).degree_pos) (labels.positive 0) b
  have hOrder (b : S) : ordinaryJetOrder (selectedPlaneDirections ∘ (p b).2.1) =
      ordinaryJetOrder (d b) :=
    Finset.sum_congr rfl fun k _ =>
      (List.perm_iff_count.mpr (receiverJet_counts (colors b k) (d b k) (hd b k))).length_eq
  let c (lab : NativePositionLocalLabel 0) := ENNReal.ofReal
    (ρ^(f (.inr lab)) * (Real.sqrt R)^(f (.inr lab)) * R^(ordinaryJetOrder (d (.inr lab))) / R^2)
  let atomPrice (lab : NativePositionLocalLabel 0) := c lab * (‖a₀ lab‖ₑ + 1)
  let price : S → ℝ≥0∞ := Sum.elim E atomPrice
  have hPrice : (∑' b, price b) < ⊤ := by
    change (∑' b, Sum.elim E atomPrice b) < ⊤
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    change (∑' b, E b) + ∑' lab, atomPrice lab < ⊤
    refine ENNReal.add_lt_top.mpr ⟨hE,?_⟩
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun lab _ => by
      dsimp [atomPrice,c]
      finiteness
  have hAtomPrice : ∀ᶠ t in l, ∀ lab, ‖a t lab‖ₑ ≤ ‖a₀ lab‖ₑ + 1 := by
    refine eventually_all.mpr fun lab => ?_
    have hlt : ‖a₀ lab‖ₑ < ‖a₀ lab‖ₑ + 1 :=
      ENNReal.lt_add_right enorm_ne_top (by norm_num)
    have h := (hAtom lab).enorm.eventually (gt_mem_nhds hlt)
    exact h.mono fun _ ht => ht.le
  let A (t : ι) (b : S) : VM (p b).1 0 := row (z t) (ζ t) (U t) (a t) b
  let B (b : S) : VM (p b).1 0 := row z₀ ζ₀ V a₀ b
  have hBound (b : S) (X : VM (p b).1 0) :
      nativePositionPlaneLabelMass κ ρ R (selectedPlaneDirections ∘ (p b).2.1) X =
        nativePositionPlaneLabelMass κ ρ R (d b) X := by
    simp only [nativePositionPlaneLabelMass, hOrder]
    rfl
  have hMass : ∀ᶠ t in l, ∀ b,
      nativePositionPlaneLabelMass κ ρ R (selectedPlaneDirections ∘ (p b).2.1) (A t b) ≤ price b := by
    filter_upwards [hBranch,hAtomPrice] with t ht hta b
    rw [hBound]
    cases b with
    | inl b => exact ht b
    | inr lab =>
        change c lab * (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
          ∂(VectorMeasure.dirac (0 : Pos (f (.inr lab)) 0) (a t lab)).variation) ≤ atomPrice lab
        rw [stagedCutoffAtom_mass (hf (.inr lab))]
        exact mul_le_mul' le_rfl (hta lab)
  have hMass₀ (b : S) :
      nativePositionPlaneLabelMass κ ρ R (selectedPlaneDirections ∘ (p b).2.1) (B b) ≤ price b := by
    rw [hBound]
    cases b with
    | inl b => exact hBranch₀ b
    | inr lab =>
        change c lab * (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
          ∂(VectorMeasure.dirac (0 : Pos (f (.inr lab)) 0) (a₀ lab)).variation) ≤ atomPrice lab
        rw [stagedCutoffAtom_mass (hf (.inr lab))]
        exact mul_le_mul' le_rfl le_self_add
  have hRows (b : S) : Tendsto (fun t => ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
      ∂(A t b - B b).variation) l (𝓝 0) := by
    cases b with
    | inl b => exact hLim b
    | inr lab =>
        change Tendsto (fun t => ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
          ∂(VectorMeasure.dirac (0 : Pos (f (.inr lab)) 0) (a t lab) -
            VectorMeasure.dirac 0 (a₀ lab)).variation) l (𝓝 0)
        refine (tendsto_iff_enorm_sub_tendsto_zero.mp (hAtom lab)).congr fun t => ?_
        rw [stagedCutoffAtom_sub]
        exact (stagedCutoffAtom_mass (hf (.inr lab)) κ R _).symm
  have hM : nativeJetPlaneFamilyMass f κ ρ R R d B ≤ ∑' b, price b :=
    ENNReal.tsum_le_tsum fun b => by
      change nativePositionPlaneLabelMass κ ρ R (d b) (B b) ≤ price b
      rw [← hBound]
      exact hMass₀ b
  have hR : R = stagedScale j / 2 := stagedScale_succ j
  obtain ⟨v,hv,_,hV,_⟩ := finiteWindowStagedPlaneSuccessor_of_commonAtoms_and_rowMass
    D z₀ ζ₀ j κ ρ hκ hρ V a₀ _ hPrice (by rw [← hR]; exact hM)
  refine ⟨v,hv,hV.trans_lt hPrice,?_⟩
  intro q
  let q' : SectorWord 0 := ⟨q.1.val,q.2,Fin.elim0⟩
  let fibre := p ⁻¹' {q'}
  let move (b : fibre) (X : VM (p b.val).1 0) : VM q'.1 0 :=
    cast (congrArg (fun y : SectorWord 0 => VM y.1 0) (show p b.val = q' from b.property)) X
  let A' (t : ι) (b : fibre) := move b (A t b.val)
  let B' (b : fibre) := move b (B b.val)
  have hF : (∑' b : fibre, price b.val) < ⊤ :=
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective price).trans_lt hPrice
  refine fixedPlaneFibreVariation_tendsto q' q.1.property.2 κ ρ R hκ hρ (stagedScale_pos _)
    A' B' (fun t => u t q') (v q') (fun b => price b.val) hF
    (hStep.mono fun _ ht => ht q') (hv q') ?_ ?_ ?_
  · filter_upwards [hMass] with t ht b
    exact fibre_price p κ ρ R (A t) price ht q' b
  · exact fun b => fibre_price p κ ρ R B price hMass₀ q' b
  · intro b
    exact fibre_rowLimit p κ R A B hRows q' b

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
