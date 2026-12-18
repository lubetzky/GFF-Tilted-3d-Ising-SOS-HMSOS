-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarTuple
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRootedOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeOmittedReserve
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumOmittedPlanar
import Mathlib.Tactic

/-! # The omitted endpoint on every labelled allocation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix MeasureTheory Lozenge Transfer Weak51
open scoped Classical ENNReal

/-- The first-large-endpoint rows of one connected order and allocation
spend a size reserve. Each cutoff uses its own planar residual and
full patch. The remaining source labels spend a second size reserve
and retain the allocation factor. -/
theorem physicalVacuumTreeSplit_omitted_allocated_mass_of_rootedSize
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (cut : TorusFirstStepCutoff)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (hweight : cut.cutoff.weights = K.weights)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ j w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ j w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    {E : Finset CoefficientRgEdge} {n k : ℕ} (word : Fin (n+1) → E)
    (owner : Fin (n+1) → Fin (k+1)) {σ δ : ℝ} (hσ : 0 ≤ σ) (hδ : 0 < δ) :
    let e := Subtype.val ∘ word
    let J := VacuumOmittedPlanarHistory D (T := T) e owner
    let row (i : J) := physicalVacuumTreeSplitRow D β ξ hT G cut S O r word (.omitted owner i)
    let A₀ p := ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c p
    let A p := ENNReal.ofReal (Real.exp (δ * p.edges.card)) *
      (ENNReal.ofReal (Real.exp (σ * p.edges.card)) * A₀ p)
    let R (j : Fin 2) := ∑' p : Fin (k+1) → TorusFirstTreesPlanarInput,
      (firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A
        (vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow S.family S.member O j)) p /
          ((k+1).factorial : ℝ≥0∞)) *
        (if blackVertex (e 0).1 ∈ (p (owner 0)).support then 1 else 0)
    let g := min D.cstar (18*D.shapeConstant)⁻¹
    (∑' i, ENNReal.ofReal ‖row i‖) ≤ ENNReal.ofReal (Real.exp (-σ*g*(T.scale : ℝ)) / a^(n+1)) *
      ((R 0 + R 1) * ENNReal.ofReal (δ⁻¹ ^ n * sourceAllocationFactor owner)) := by
  intro e J row A₀ A R g
  let F (p : TorusFirstTreesPlanarInput) := Real.exp (σ * p.edges.card)
  let A₁ p := ENNReal.ofReal (F p) * A₀ p
  let sizeFactor (p : Fin (k+1) → TorusFirstTreesPlanarInput) := ∏ v, F (p v)
  let U := VacuumPlanarTuple T e owner
  let I := Σ p : U, VacuumBarePlanarHistory p.val.1
  let bare (j : Fin 2) (i : I) := physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O e owner i.1 i.2 j
  let scaled (j : Fin 2) (i : I) :=
    ((sizeFactor i.1.val.1 : ℝ) : ℂ) * (((a^(n+1) : ℝ) : ℂ) * bare j i)
  let sourceCost := ENNReal.ofReal (δ⁻¹ ^ n * sourceAllocationFactor owner)
  have hscaled (j : Fin 2) : (∑' i : I, ENNReal.ofReal ‖scaled j i‖) ≤ R j * sourceCost := by
    let line := vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow S.family S.member O j)
    rw [ENNReal.tsum_sigma']
    apply vacuumTreeSplit_planarAllocated_mass_le_of_tupleBounds T e owner
      (fun p h => scaled j ⟨p,h⟩) A₁ line hδ
    intro p
    have H := physicalVacuumBarePlanarCutoff_orderedTupleBound_of_localMass Q S O j K hK u W B hGram
      L M m a hm ha ha₁ hdet (hlocal j) (hmass j) e k owner p
    have hn : 0 ≤ sizeFactor p.val.1 := Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)
    simp only [scaled,bare,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn,
      ENNReal.ofReal_mul hn, ENNReal.tsum_mul_left]
    rw [vacuumFirstChange_tupleWeight_mul_endpointFactors]
    have hF : (∏ v, ENNReal.ofReal (F (p.val.1 v))) = ENNReal.ofReal (sizeFactor p.val.1) :=
      (ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)).symm
    rw [hF, mul_div_assoc, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ bot_le
    simpa only [norm_mul,Complex.norm_real] using H
  let forget (i : J) : I := ⟨i.1,i.2.1⟩
  have hforget : Function.Injective forget := by
    rintro ⟨p,h,v⟩ ⟨q,h',w⟩ he
    obtain rfl : p = q := congrArg Sigma.fst he
    have hh : h = h' := eq_of_heq (Sigma.mk.inj he).2
    subst h'
    have hn : ¬ VacuumPlanarTupleRegular D p := by
      intro hp
      obtain ⟨P,hP,hn⟩ := v.property.1
      exact (not_lt_of_ge hn) (hp v.val P hP)
    have hv := Subtype.ext ((vacuumPlanarTuple_existsUnique_firstLarge D p hn).unique v.property w.property)
    rw [hv]
  let decay := Real.exp (-σ*g*(T.scale : ℝ)) / a^(n+1)
  have hdecay : 0 ≤ decay := div_nonneg (Real.exp_nonneg _) (pow_nonneg ha.le _)
  have hrow (i : J) : ENNReal.ofReal ‖row i‖ ≤
      ENNReal.ofReal decay * (ENNReal.ofReal ‖scaled 0 (forget i)‖ + ENNReal.ofReal ‖scaled 1 (forget i)‖) := by
    let p := i.1.val.1
    let v := i.2.2.val
    obtain ⟨P,hP,hsize⟩ := i.2.2.property.1
    have hn (j : Fin (k+1)) : 1 ≤ F (p j) :=
      Real.one_le_exp (mul_nonneg hσ (by positivity))
    have hlarge : Real.exp (σ*g*(T.scale : ℝ)) ≤ F (p v) := by
      unfold F
      rw [show p v = .inl P from hP]
      change Real.exp (σ*g*(T.scale : ℝ)) ≤ Real.exp (σ * (rgPlanarPatternEdges P).card)
      rw [rgPlanarPatternEdges_card]
      apply Real.exp_le_exp.mpr
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsize hσ
    have hprod : F (p v) ≤ sizeFactor p := by
      unfold sizeFactor
      rw [← Finset.mul_prod_erase Finset.univ (fun j => F (p j)) (Finset.mem_univ v)]
      exact le_mul_of_one_le_right (Real.exp_nonneg _)
        (Finset.one_le_prod₀ (fun j _ => hn j))
    have hcap : 1 ≤ decay * (sizeFactor p * a^(n+1)) := by
      have h := mul_le_mul_of_nonneg_left (hlarge.trans hprod) (Real.exp_nonneg (-σ*g*(T.scale : ℝ)))
      rw [← Real.exp_add,show -σ*g*(T.scale : ℝ) + σ*g*(T.scale : ℝ) = 0 by ring,Real.exp_zero] at h
      convert h using 1
      dsimp only [decay]
      field_simp
    have hdom (j : Fin 2) : ENNReal.ofReal ‖bare j (forget i)‖ ≤
        ENNReal.ofReal decay * ENNReal.ofReal ‖scaled j (forget i)‖ := by
      rw [← ENNReal.ofReal_mul hdecay]
      apply ENNReal.ofReal_le_ofReal
      have hnonneg : 0 ≤ sizeFactor p := Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)
      simpa only [scaled,forget,p,norm_mul,Complex.norm_real,Real.norm_of_nonneg hnonneg,
        Real.norm_of_nonneg (pow_nonneg ha.le _),mul_assoc,one_mul] using
        (mul_le_mul_of_nonneg_right hcap (norm_nonneg (bare j (forget i))))
    change ENNReal.ofReal ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O
      e owner i.1 i.2.1 0 - physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O
      e owner i.1 i.2.1 1‖ ≤ _
    rw [hweight]
    refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),mul_add]
    exact add_le_add (hdom 0) (hdom 1)
  refine (ENNReal.tsum_le_tsum hrow).trans ?_
  rw [ENNReal.tsum_mul_left,Summable.tsum_add ENNReal.summable ENNReal.summable, add_mul]
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply add_le_add <;> exact
    (ENNReal.tsum_comp_le_tsum_of_injective hforget _).trans (hscaled _)

/-- The omitted rows at one assigned source allocation have a quantitative
branching bound from the reserved planar activity and line budgets.
Both cutoffs use the same numerical bounds. -/
theorem physicalVacuumTreeSplit_omitted_allocated_mass_of_rootedActivity
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (cut : TorusFirstStepCutoff)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (hweight : cut.cutoff.weights = K.weights)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ j w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ j w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    {E : Finset CoefficientRgEdge} {n k : ℕ} (word : Fin (n+1) → E)
    (owner : Fin (n+1) → Fin (k+1)) {σ δ : ℝ} (hσ : 0 ≤ σ) (hδ : 0 < δ)
    {v : ℝ} (hv : 0 < v) (G₀ A₁ : ℝ≥0∞)
    (hline : ∀ j x, (∑' y, vacuumPlanarAbsorbedLine
      (physicalVacuumNativeLatticeRow S.family S.member O j) x y) ≤ G₀)
    (hactivity : ∀ x, (∑' p : TorusFirstTreesPlanarInput,
      if x ∈ p.support then
        (ENNReal.ofReal (Real.exp (δ * p.edges.card)) *
          (ENNReal.ofReal (Real.exp (σ * p.edges.card)) *
            ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c p)) *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) p.support else 0) ≤ A₁) :
    let e := Subtype.val ∘ word
    let J := VacuumOmittedPlanarHistory D (T := T) e owner
    let row (i : J) := physicalVacuumTreeSplitRow D β ξ hT G cut S O r word (.omitted owner i)
    let g := min D.cstar (18*D.shapeConstant)⁻¹
    (∑' i, ENNReal.ofReal ‖row i‖) ≤ ENNReal.ofReal (Real.exp (-σ*g*(T.scale : ℝ)) / a^(n+1)) *
      ((2 * (A₁ * (4*(G₀*A₁/ENNReal.ofReal v))^k)) *
        ENNReal.ofReal (δ⁻¹ ^ n * sourceAllocationFactor owner)) := by
  intro e J row g
  let A₀ p := ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c p
  let A (p : TorusFirstTreesPlanarInput) := ENNReal.ofReal (Real.exp (δ * p.edges.card)) *
    (ENNReal.ofReal (Real.exp (σ * p.edges.card)) * A₀ p)
  let line (j : Fin 2) := vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow S.family S.member O j)
  let R (j : Fin 2) := ∑' p : Fin (k+1) → TorusFirstTreesPlanarInput,
    (firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A (line j) p /
      ((k+1).factorial : ℝ≥0∞)) *
      (if blackVertex (e 0).1 ∈ (p (owner 0)).support then 1 else 0)
  have h (j : Fin 2) : R j ≤ A₁ * (4*(G₀*A₁/ENNReal.ofReal v))^k := by
    have hsymm (x y : HexVertex) : line j x y = line j y x := by
      simp only [line, vacuumPlanarAbsorbedLine, add_comm]
    exact vacuumTreeSplit_fixedOwner_rootedOrder_le k (owner 0)
      TorusFirstTreesPlanarInput.support A (line j) hsymm v hv G₀ A₁
      (hline j) hactivity (blackVertex (e 0).1)
  refine (physicalVacuumTreeSplit_omitted_allocated_mass_of_rootedSize Q hT G cut S O r
    K hK hweight u W B hGram L M m a hm ha ha₁ hdet hlocal hmass word owner hσ hδ).trans ?_
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply mul_le_mul_of_nonneg_right _ bot_le
  rw [two_mul]
  exact add_le_add (h 0) (h 1)

end TiltedIsing.Impl.RG.Packet3

