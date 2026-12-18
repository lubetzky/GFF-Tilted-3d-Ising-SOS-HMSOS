-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletPlanarMixed
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletPlanarMixed
import TiltedIsing.Impl.RG.MovingFirstIntegrationTranslation
import TiltedIsing.Impl.RG.BulkFirstStepCanonicalTranslation
import Mathlib.Tactic

/-! # Planar mixed scalar transport between entropy patch choices -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

private theorem sampledUVCombinedSupport_changePacking (L L' : ℕ+)
    (M M' : Dimers.PlaneHoneycombMatching) (p : FirstSourceCombinedInput) :
    firstTreePatchSupport (firstSourceCombinedData L' M' p).2.2 =
      (firstTreePatchSupport (firstSourceCombinedData L M p).2.2).image
        (translateHex (firstBulkFourierShift 0)) := by
  have hz : translateHex (firstBulkFourierShift 0) = id := by
    funext x
    have hzero : firstBulkFourierShift (0 : HexCoord) = 0 := rfl
    rw [hzero]
    rcases x with ⟨x, b⟩
    simp [translateHex]
  rw [hz, Finset.image_id, firstSourceCombinedPattern_support, firstSourceCombinedPattern_support]

private theorem sampledUVCombinedWord_prod_changePacking
    (L L' : ℕ+) (M M' : Dimers.PlaneHoneycombMatching) (p : FirstSourceCombinedInput)
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (f : Fin (firstSourceCombinedData L' M' p).1 × Bool → Y) :
    let S := (firstSourceCombinedData L M p).2.2
    let S' := (firstSourceCombinedData L' M' p).2.2
    let e := firstBulkTranslatedSlotMap S S' (firstBulkFourierShift 0)
      (sampledUVCombinedSupport_changePacking L L' M M' p)
    ((firstSourceCombinedWord L' M' p).map (fun j => ExteriorAlgebra.ι ℂ (f j))).prod =
      ((firstSourceCombinedWord L M p).map (fun j => ExteriorAlgebra.ι ℂ (f (e j)))).prod := by
  cases p with
  | inl q =>
    have hz : rgTranslatePlanarEdge (0 : HexCoord) = id := by
      funext e
      simp [rgTranslatePlanarEdge, translateHex]
    exact firstBulkCanonicalWord_prod_translate L L' M M' q.1 q.1 q.2 q.2 0
      (by rw [hz, Set.image_id]) f
  | inr q =>
    intro S S' e
    let f₀ : Fin 1 × Bool → Y := f
    let e₀ : Fin 1 × Bool → Fin 1 × Bool := e
    have hid : e₀ = id := by
      funext j
      apply Prod.ext
      · exact Subsingleton.elim _ _
      · have hc := @firstBulkTranslatedSlotMap_color 1 0 1 0 S S' (firstBulkFourierShift 0)
          (sampledUVCombinedSupport_changePacking L L' M M' (.inr q)) j
        exact hc
    change (([(0, true), (0, false)] : List (Fin 1 × Bool)).map
      (fun j => ExteriorAlgebra.ι ℂ (f₀ j))).prod =
      (([(0, true), (0, false)] : List (Fin 1 × Bool)).map
        (fun j => ExteriorAlgebra.ι ℂ (f₀ (e₀ j)))).prod
    rw [hid]
    rfl

private theorem sampledUVPatchWordMap_eq_of_color
    {I : Type*} {n n' : I → ℕ}
    (e : ∀ v, Fin (n v) × Bool → Fin (n' v) × Bool)
    (hcolor : ∀ v x, (e v x).2 = x.2) (v : I) (x : Fin (n v) × Bool) :
    firstBulkPatchWordMap (fun v j => (e v (j, true)).1) (fun v j => (e v (j, false)).1) v x =
      e v x := by
  apply Prod.ext
  · rcases x with ⟨j, b⟩
    cases b <;> rfl
  · rw [firstBulkPatchWordMap]
    exact (hcolor v x).symm

private theorem sampledUVPlanarCumulant_eq_of_patches
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    {r : ℕ} {n n' t t' : Fin (r + 1) → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (S' : ∀ v, SelectedPatchSupport (n' v) (t' v))
    (word : ∀ v, List (Fin (n v) × Bool)) (word' : ∀ v, List (Fin (n' v) × Bool))
    (coef : Fin (r + 1) → ℂ)
    (hs : ∀ v, firstTreePatchSupport (S' v) =
      (firstTreePatchSupport (S v)).image (translateHex (firstBulkFourierShift 0))) :
    let e v := firstBulkTranslatedSlotMap (S v) (S' v) (firstBulkFourierShift 0) (hs v)
    let site := (Fin.elim0 : Fin 0 → HexCoord)
    let g := firstStepFamilyPatchOriginalExternal S D member 1 site
    let g' := firstStepFamilyPatchOriginalExternal S' D member 1 site
    (∀ v (f : Fin (n' v) × Bool → (GeneratorSpace (Fintype.card (Σ i, Fin (n' i))) × GeneratorSpace 0)),
      ((word' v).map (fun j => ExteriorAlgebra.ι ℂ (f j))).prod =
        ((word v).map (fun j => ExteriorAlgebra.ι ℂ (f (e v j)))).prod) →
    gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S' D member)
      (fun v => coef v • ((word' v).map (fun j =>
        ExteriorAlgebra.ι ℂ (firstTreePatchFullVector g' (⟨v, j.1⟩, j.2)))).prod) =
    gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S D member)
      (fun v => coef v • ((word v).map (fun j =>
        ExteriorAlgebra.ι ℂ (firstTreePatchFullVector g (⟨v, j.1⟩, j.2)))).prod) := by
  intro e site g g' hword
  let ew v j := (e v (j, true)).1
  let eb v j := (e v (j, false)).1
  have he := firstStepFamilyOriginalWordCumulant_reindex_translate S S' ew eb D member 1 site
    (firstBulkFourierShift 0)
    (fun v => (firstBulkTranslatedSlotMap_endpoints (S v) (S' v) _ (hs v)).1)
    (fun v => (firstBulkTranslatedSlotMap_endpoints (S v) (S' v) _ (hs v)).2) word coef
  have hcolor (v : Fin (r + 1)) (x : Fin (n v) × Bool) : (e v x).2 = x.2 :=
    firstBulkTranslatedSlotMap_color (S v) (S' v) (firstBulkFourierShift 0) (hs v) x
  have hmap (v : Fin (r + 1)) (x : Fin (n v) × Bool) :
      firstBulkPatchWordMap ew eb v x = e v x :=
    sampledUVPatchWordMap_eq_of_color e hcolor v x
  have hsite : (fun i => site i + firstBulkFourierShift 0) = site :=
    funext fun j => j.elim0
  simp only [hmap, hsite] at he
  refine Eq.trans ?_ he
  apply congrArg (gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S' D member))
  funext v
  simpa only [hcolor] using congrArg (coef v • ·)
    (hword v (fun j => firstTreePatchFullVector g' (⟨v, j.1⟩, j.2)))

set_option backward.isDefEq.respectTransparency false in
private theorem sampledUVPlanarCombinedCumulant_eq_of_patchChoice
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (L L' : ℕ+) (M M' : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstSourceCombinedInput) (coef : Fin (r + 1) → ℂ) :
    firstStepFamilySourceCombinedCumulant L' M' D member 1 (Fin.elim0 : Fin 0 → HexCoord) p coef =
      firstStepFamilySourceCombinedCumulant L M D member 1 (Fin.elim0 : Fin 0 → HexCoord) p coef := by
  exact sampledUVPlanarCumulant_eq_of_patches D member
    (fun v => (firstSourceCombinedData L M (p v)).2.2)
    (fun v => (firstSourceCombinedData L' M' (p v)).2.2)
    (fun v => firstSourceCombinedWord L M (p v)) (fun v => firstSourceCombinedWord L' M' (p v)) coef
    (fun v => sampledUVCombinedSupport_changePacking L L' M M' (p v))
    (fun v f => sampledUVCombinedWord_prod_changePacking L L' M M' (p v) f)

/-- The centered planar scalar on the original mixed labels is
independent of the packing used to compute each selected patch.
This identifies the scalar tail computed with a common entropy
packing with the row of the actual chosen bulk member
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledUVPlanarRow_eq_of_patchChoice
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (L L' : ℕ+) (M M' : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) :
    hmsosMovingFirstStepSourceSummand Q D L' M' sites member E A ∅ i =
      hmsosMovingFirstStepSourceSummand Q D L M sites member E A ∅ i := by
  rw [sampledUVPlanarRow_eq_logDifference, sampledUVPlanarRow_eq_logDifference]
  have h (B : CoefficientRgFiniteSource E) :
      firstStepFamilySourceCombinedLogCoefficient L' M' D member 1 (Fin.elim0 : Fin 0 → HexCoord)
        (firstSourceFiniteInputMap E) (hmsosSampledUVPlanarInputCoefficient Q D.weights E B) i ∅ =
      firstStepFamilySourceCombinedLogCoefficient L M D member 1 (Fin.elim0 : Fin 0 → HexCoord)
        (firstSourceFiniteInputMap E) (hmsosSampledUVPlanarInputCoefficient Q D.weights E B) i ∅ := by
    simp only [firstStepFamilySourceCombinedLogCoefficient, firstStepFamilySourceCombinedSeriesTerm,
      sampledUVPlanarCombinedCumulant_eq_of_patchChoice D member L L' M M']
  exact congrArg₂ (· - ·) (h A) (h 0)

end TiltedIsing.Impl.Transfer

end
