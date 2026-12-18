-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOmittedMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOmittedMass
import Mathlib.Tactic

/-! # Size-reserved rooted sum of the actual omitted vacuum rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix MeasureTheory Lozenge Transfer Weak51
open scoped Classical ENNReal

private theorem vacuumFirstChange_tupleWeight_mul_endpointFactors {P X : Type*}
    {k : ℕ} (support : P → Finset X) (A F : P → ℝ≥0∞)
    (line : X → X → ℝ≥0∞) (p : Fin (k+1) → P) :
    firstTreePatternTupleWeight support (fun p => F p * A p) line p =
      (∏ v, F (p v)) * firstTreePatternTupleWeight support A line p := by
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  simp only [Finset.prod_mul_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

/-- A repeated-source omitted row is charged to the same rooted series
as its two actual bare cutoff contractions, with an additional size
reserve in the input activity. The first omitted endpoint is counted
once. Both factorials are the ones in the bare rows.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumFirstChange_omitted_repeated_mass_of_rootedSize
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
    {E : Finset CoefficientRgEdge} (e : E) {σ : ℝ} (hσ : 0 ≤ σ) :
    let word : Fin 2 → E := fun _ => e
    let J := Σ k, VacuumOmittedPlanarCutoffHistory D T (Subtype.val ∘ word) k
    let row (i : J) := physicalVacuumFirstChangeRow D β ξ hT G cut S O r word (.omitted i.2.1 i.2.2)
    let A p := (∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c p) *
      ENNReal.ofReal (Real.exp (σ * p.edges.card)) * (1 + (p.edges.card : ℝ≥0∞))
    let R (j : Fin 2) := firstTreePatternSeries TorusFirstTreesPlanarInput.support A
      (vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow S.family S.member O j))
      (blackVertex e.val.1)
    let g := min D.cstar (18*D.shapeConstant)⁻¹
    (∑' i, ENNReal.ofReal ‖row i‖) ≤ ENNReal.ofReal (Real.exp (-σ*g*(T.scale : ℝ)) / a^2) *
      (R 0 + R 1) := by
  intro word J row A R g
  let e' := Subtype.val ∘ word
  let I := Σ k, VacuumFullPlanarCutoffHistory T e' k
  let F (p : TorusFirstTreesPlanarInput) := Real.exp (σ * p.edges.card)
  let A₀ p := ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c p
  let A₁ (p : TorusFirstTreesPlanarInput) := ENNReal.ofReal (F p) * A₀ p
  let sizeFactor {k : ℕ} (p : Fin (k+1) → TorusFirstTreesPlanarInput) := ∏ v, F (p v)
  let bare (j : Fin 2) (i : I) :=
    physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O e' i.2.1 i.2.2.1 i.2.2.2 j
  let scaled (j : Fin 2) (i : I) := ((sizeFactor i.2.2.1.val.1 : ℝ) : ℂ) * (((a^2 : ℝ) : ℂ) * bare j i)
  have hscaled (j : Fin 2) : (∑' i : I, ENNReal.ofReal ‖scaled j i‖) ≤ R j := by
    let line := vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow S.family S.member O j)
    have hline (x y : HexVertex) : line x y = line y x := by
      unfold line vacuumPlanarAbsorbedLine
      dsimp only
      rw [add_comm]
    have htu := vacuumFullPlanarCutoff_mass_le_of_tupleBound T e' (scaled j) A₁ line hline
    refine (htu ?_).trans_eq ?_
    · intro k owner p
      have H := physicalVacuumBarePlanarCutoff_tupleBound_of_localMass Q S O j K hK u W B hGram
        L M m a hm ha ha₁ hdet (hlocal j) (hmass j) e' k owner p
      have hn : 0 ≤ sizeFactor p.val.1 := Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)
      simp only [scaled,bare,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn,
        ENNReal.ofReal_mul hn, ENNReal.tsum_mul_left]
      rw [vacuumFirstChange_tupleWeight_mul_endpointFactors]
      have hF : (∏ v, ENNReal.ofReal (F (p.val.1 v))) = ENNReal.ofReal (sizeFactor p.val.1) :=
        (ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)).symm
      rw [hF, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ bot_le
      simpa only [norm_mul,Complex.norm_real] using H
    · dsimp only [R,A₁,A,A₀,F]
      simp only [mul_comm (ENNReal.ofReal _),line,e',Function.comp_apply,word]
  let forget (i : J) : I := ⟨i.1,i.2.1,i.2.2.1,i.2.2.2.1⟩
  let δ := Real.exp (-σ*g*(T.scale : ℝ)) / a^2
  have hδ : 0 ≤ δ := div_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hrow (i : J) : ENNReal.ofReal ‖row i‖ ≤
      ENNReal.ofReal δ * (ENNReal.ofReal ‖scaled 0 (forget i)‖ + ENNReal.ofReal ‖scaled 1 (forget i)‖) := by
    let p := i.2.2.1.val.1
    let v := i.2.2.2.2.val
    obtain ⟨P,hP,hsize⟩ := i.2.2.2.2.property.1
    have hn (j : Fin (i.1+1)) : 1 ≤ F (p j) :=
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
    have hcap : 1 ≤ δ * (sizeFactor p * a^2) := by
      have h := mul_le_mul_of_nonneg_left (hlarge.trans hprod) (Real.exp_nonneg (-σ*g*(T.scale : ℝ)))
      rw [← Real.exp_add,show -σ*g*(T.scale : ℝ) + σ*g*(T.scale : ℝ) = 0 by ring,Real.exp_zero] at h
      convert h using 1
      dsimp only [δ]
      field_simp
    have hdom (j : Fin 2) : ENNReal.ofReal ‖bare j (forget i)‖ ≤
        ENNReal.ofReal δ * ENNReal.ofReal ‖scaled j (forget i)‖ := by
      rw [← ENNReal.ofReal_mul hδ]
      apply ENNReal.ofReal_le_ofReal
      have hnonneg : 0 ≤ sizeFactor p := Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)
      simpa only [scaled,forget,p,norm_mul,Complex.norm_real,Real.norm_of_nonneg hnonneg,
        Real.norm_of_nonneg (sq_nonneg a),mul_assoc,one_mul] using
        (mul_le_mul_of_nonneg_right hcap (norm_nonneg (bare j (forget i))))
    change ENNReal.ofReal ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O
      e' i.2.1 i.2.2.1 i.2.2.2.1 0 -
        physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O
      e' i.2.1 i.2.2.1 i.2.2.2.1 1‖ ≤ _
    rw [hweight]
    refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),mul_add]
    exact add_le_add (hdom 0) (hdom 1)
  refine (ENNReal.tsum_le_tsum hrow).trans ?_
  rw [ENNReal.tsum_mul_left,Summable.tsum_add ENNReal.summable ENNReal.summable]
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply add_le_add <;> exact
    (ENNReal.tsum_comp_le_tsum_of_injective (vacuumPlanarOmitted_forget_injective D T e') _).trans (hscaled _)

end TiltedIsing.Impl.RG.Packet3

