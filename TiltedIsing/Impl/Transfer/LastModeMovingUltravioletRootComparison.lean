-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularDensityBound
public import TiltedIsing.Impl.Transfer.LastModeSourceFormula

/-! # Assembly of the signed ultraviolet comparison at one physical root -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann
open scoped Classical ENNReal

private theorem tsum_split_predicate {X : Type*} (f : X → ℂ) (hs : Summable f) (P : X → Prop) :
    (∑' i : X, f i) = (∑' i : {i // P i}, f i.val) + ∑' i : {i // ¬ P i}, f i.val := by
  let e : {i // P i} ⊕ {i // ¬ P i} ≃ X :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x => if hx : P x then .inl ⟨x, hx⟩ else .inr ⟨x, hx⟩
      left_inv := by
        intro i
        cases i with
        | inl i => exact dite_eq_left i.property
        | inr i => exact dite_eq_right i.property
      right_inv := by intro x; dsimp only; split <;> rfl }
  rw [← e.tsum_eq f]
  exact Summable.tsum_sum (hs.comp_injective Subtype.val_injective) (hs.comp_injective Subtype.val_injective)

/-- Combine the signed regular comparison with the exceptional torus
tail, the embedded planar size tail, and the collision correction at
a physical root. All terms carry the actual sign and footprint
apportionment of the moving vacuum (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_rootDifference_le_of_regular_and_tails
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    {T : RGTorusShape} (hT : T ∈ D.tori) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (cut : TorusFirstStepCutoff)
    (c : ℝ) {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (F : FirstStepFamilyData ι C)
    (member : ι) (x : HexCoord)
    (a r et ep ec : ℝ) (het : 0 ≤ et) (hep : 0 ≤ ep) (hec : 0 ≤ ec) :
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅)
    let q := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
    let rooted := {i : I // q x ∈ witnessFirstStepVacuumCells i}
    let regular := {i : rooted // ¬ torusFirstStepImageTorusLarge T a i.val}
    let large := {i : rooted // torusFirstStepImageTorusLarge T a i.val}
    let input (p : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
      torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1)
        out (torusFirstTreesInputPattern p)
        (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
          torusFirstTreesInputBaseScalar D β ξ hT F.weights y p *
          torusFirstTreesInputSourceFactor (fun _ => 0) p)
    let torus (i : I) := grassmannScalarPart d
      (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T S.family S.member y)
        (fun j => input (i.2 j))) / ((i.1 + 1).factorial : ℂ) / ((witnessFirstStepVacuumCells i).card : ℂ)
    let plana := lastMode_movingPlanarVacuumRootTerm Q L M F member x
    let embedded := WitnessFirstStepEmbeddedVacuumTuple T x
    let small (i : embedded) := ∀ j, (rgPlanarPatternSize (i.val.2 j).1 : ℝ) < a * (T.scale : ℝ)
    let collision (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      x ∈ witnessFirstStepPlanarVacuumCells i ∧
        ¬ Set.InjOn q (witnessFirstStepPlanarVacuumCells i : Set HexCoord)
    Summable (fun i : regular => ‖torus i.val.val‖) →
    Summable (fun i => ‖plana i‖) →
    ‖(∑' i : regular, torus i.val.val) - (∑' i : {i : embedded // small i}, plana i.val.val)‖ ≤ r →
    (∑' i : large, ENNReal.ofReal ‖torus i.val.val‖) ≤ ENNReal.ofReal et →
    (∑' i : {i : embedded // ¬ small i}, ENNReal.ofReal ‖plana i.val.val‖) ≤ ENNReal.ofReal ep →
    (∑' i : {i // collision i}, ENNReal.ofReal ‖plana i.val‖) ≤ ENNReal.ofReal ec →
    ‖(∑' i : rooted, torus i.val) - ∑' i, plana i‖ ≤ r + et + ep + ec := by
  intro I q rooted regular large input torus plana embedded small collision
    hreg hplan hdiff ht hp hc
  have htail (Y : Type) (f : Y → ℂ) (B : ℝ) (hB : 0 ≤ B)
      (h : (∑' i, ENNReal.ofReal ‖f i‖) ≤ ENNReal.ofReal B) :
      Summable (fun i => ‖f i‖) ∧ ‖∑' i, f i‖ ≤ B := by
    obtain ⟨hs, hb⟩ := torusFirstStep_summable_of_ofReal_le (fun i => norm_nonneg (f i))
      ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal hB] at hb
    exact ⟨hs, (norm_tsum_le_tsum_norm hs).trans hb⟩
  obtain ⟨hts, htb⟩ := htail large (fun i => torus i.val.val) et het ht
  have hpb := (htail {i : embedded // ¬ small i} (fun i => plana i.val.val) ep hep hp).2
  have hcb := (htail {i // collision i} (fun i => plana i.val) ec hec hc).2
  let big (i : rooted) := torusFirstStepImageTorusLarge T a i.val
  have htor : Summable (fun i : rooted => torus i.val) := by
    let e : large ⊕ regular ≃ rooted :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i => if hi : big i then .inl ⟨i, hi⟩ else .inr ⟨i, hi⟩
        left_inv := by
          intro i
          cases i with
          | inl i => exact dite_eq_left i.property
          | inr i => exact dite_eq_right i.property
        right_inv := by intro i; dsimp only; split <;> rfl }
    apply e.summable_iff.mp
    have he : (fun i : rooted => torus i.val) ∘ e =
        Sum.elim (fun i : large => torus i.val.val) (fun i : regular => torus i.val.val) := by
      funext i
      cases i <;> rfl
    rw [he]
    apply Summable.sum
    · exact hts.of_norm
    · exact hreg.of_norm
  have hsplitTor := tsum_split_predicate (fun i : rooted => torus i.val) htor big
  let IP := FirstTreeInputTupleIndex FirstTreeCanonicalInput
  let rootP (i : IP) := x ∈ witnessFirstStepPlanarVacuumCells i
  let injects (i : {i : IP // rootP i}) :=
    Set.InjOn q (witnessFirstStepPlanarVacuumCells i.val : Set HexCoord)
  have hrootP : (∑' i, plana i) = ∑' i : {i : IP // rootP i}, plana i.val := by
    symm
    refine (tsum_subtype {i : IP | rootP i} plana).trans (tsum_congr fun i => ?_)
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
    by_cases hi : rootP i
    · exact ite_eq_left hi
    · rw [ite_eq_right hi]
      exact (ite_eq_right hi).symm
  have hsplitPl := tsum_split_predicate (fun i : {i : IP // rootP i} => plana i.val)
    (hplan.of_norm.comp_injective Subtype.val_injective) injects
  let eemb : {i : {i : IP // rootP i} // injects i} ≃ embedded :=
    { toFun := fun i => ⟨i.val.val, i.val.property, i.property⟩
      invFun := fun i => ⟨⟨i.val, i.property.1⟩, i.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let ecol : {i : {i : IP // rootP i} // ¬ injects i} ≃ {i // collision i} :=
    { toFun := fun i => ⟨i.val.val, i.val.property, i.property⟩
      invFun := fun i => ⟨⟨i.val, i.property.1⟩, i.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsplitEmb := tsum_split_predicate (fun i : embedded => plana i.val)
    (hplan.of_norm.comp_injective Subtype.val_injective) small
  have hPl : (∑' i, plana i) =
      ((∑' i : {i : embedded // small i}, plana i.val.val) +
        ∑' i : {i : embedded // ¬ small i}, plana i.val.val) + ∑' i : {i // collision i}, plana i.val := by
    rw [hrootP, hsplitPl]
    exact congrArg₂ (· + ·) ((eemb.tsum_eq fun i => plana i.val).trans hsplitEmb)
      (ecol.tsum_eq fun i => plana i.val)
  rw [hsplitTor, hPl]
  let tr := ∑' i : regular, torus i.val.val
  let te := ∑' i : large, torus i.val.val
  let pr := ∑' i : {i : embedded // small i}, plana i.val.val
  let pe := ∑' i : {i : embedded // ¬ small i}, plana i.val.val
  let pc := ∑' i : {i // collision i}, plana i.val
  change ‖te + tr - ((pr + pe) + pc)‖ ≤ _
  have h : te + tr - ((pr + pe) + pc) = ((tr - pr) + te - pe) - pc := by abel
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hdiff htb)) hpb)) hcb)

end TiltedIsing.Impl.Transfer
