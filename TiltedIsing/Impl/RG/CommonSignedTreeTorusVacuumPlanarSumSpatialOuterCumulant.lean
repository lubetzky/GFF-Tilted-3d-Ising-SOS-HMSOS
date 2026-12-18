-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterWord
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceKernel
import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants
import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution
import TiltedIsing.Impl.RG.FirstTreesSourceConvolution
import Mathlib.Tactic

/-! # Pull the moving outer cumulant back to the original site polynomial -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

private theorem vacuumPlanar_twoColour_black {d : ℕ} (a : Fin d → ℂ) :
    firstTreeTwoColourVector a (fun _ => 0) = ∑ j, a j • blackVector j := by
  classical
  have h (j : Fin d) : blackVector j = firstTreeTwoColourVector (Pi.single j 1) 0 := by
    funext z
    let k := Fin.cast (two_mul d) z
    have hz : Fin.cast (two_mul d).symm k = z := by simp [k]
    rw [← hz]
    refine Fin.addCases ?_ ?_ k
    · intro i
      simp [blackVector, firstTreeTwoColourVector, Pi.single_apply, Fin.ext_iff]
    · intro i
      simp only [firstTreeTwoColourVector, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right,
        Pi.zero_apply]
      simp [blackVector, Pi.single_apply, Fin.ext_iff,
        show i.val + d ≠ j.val by omega]
  simp_rw [h, firstTreeTwoColourVector_sum_smul]
  congr 1
  · funext j
    simp [Pi.single_apply, mul_ite]
  · funext j
    simp

private theorem vacuumPlanar_twoColour_white {d : ℕ} (a : Fin d → ℂ) :
    firstTreeTwoColourVector (fun _ => 0) a = ∑ j, a j • whiteVector j := by
  classical
  have h (j : Fin d) : whiteVector j = firstTreeTwoColourVector 0 (Pi.single j 1) := by
    funext z
    let k := Fin.cast (two_mul d) z
    have hz : Fin.cast (two_mul d).symm k = z := by simp [k]
    rw [← hz]
    refine Fin.addCases ?_ ?_ k
    · intro i
      simp [whiteVector, firstTreeTwoColourVector, Fin.ext_iff,
        show d + j.val ≠ i.val by omega]
    · intro i
      simp only [firstTreeTwoColourVector, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right]
      simp [whiteVector, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
  simp_rw [h, firstTreeTwoColourVector_sum_smul]
  congr 1
  · funext j
    simp
  · funext j
    simp [Pi.single_apply, mul_ite]

/-- A moving outer tuple fits the original site window if its complete input
patches fit the reflected window. On that window its original Gaussian
cumulant, mapped on the external generators, is the cumulant of the original
site monomials. The two color blocks use the same exterior kernel and the
actual reciprocal scale weights. -/
theorem vacuumPlanarSpatial_outerCumulant_eq_site
    {I : Type*} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r n d m : ℕ}
    (inputs : Fin (r+1) → FirstSourceCombinedInput) (c : Fin (r+1) → ℂ)
    (W : Finset HexVertex) (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (hsite : ∀ x ∈ W, s (loc x) = torusFirstStepModeCoordinates x.1)
    (hW : ∀ i, (vacuumPlanarOriginalOuterInput (inputs i)).support ⊆ W)
    (site : Fin d → Pt) (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m) :
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => K.covariance.kernel z (s u - s v)
    let B (u : Fin n) (j : Fin d) :=
      (Real.sqrt C.scale : ℂ) * K.externalKernel z (s u - site j)
    let A (u : Fin n) (j : Fin d) :=
      (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (site j - s u)
    let F := firstStepGaussianLinearGeneratorMap B A
    ExteriorAlgebra.map P
      (movingFirstSourceCombinedCumulant L M K z 1 (fun j => -site j) inputs c) =
      gaussianCovarianceJointCumulant fast (fun i =>
        ExteriorAlgebra.map (LinearMap.id.prod (P.comp F))
          (vacuumPlanarWindowInput loc
            (fun Q => (-1 : ℂ)^Q.edges.card * c i)
            (vacuumPlanarOriginalOuterInput (inputs i)))) := by
  intro fast B A F
  let V (x : HexVertex) : GeneratorSpace n := if x.2 then whiteVector (loc x)
    else blackVector (loc x)
  let S (i : Fin (r+1)) := (firstSourceCombinedData L M (inputs i)).2.2
  let p (i : Fin (r+1)) := (firstSourceCombinedData L M (inputs i)).1
  let J := Fintype.card (Σ i : Fin (r+1), Fin (p i))
  let E := firstStepFamilyPatchOriginalExternal S K z 1 (fun j => -site j)
  let b (j : Fin J) := loc (whiteVertex ((S (firstTreePatchEnum p j).1).white
    (firstTreePatchEnum p j).2))
  let w (j : Fin J) := loc (blackVertex ((S (firstTreePatchEnum p j).1).black
    (firstTreePatchEnum p j).2))
  have href (x : Pt) : selectedPatchFourierCoord (-x) = -torusFirstStepModeCoordinates x := by
    ext <;> simp [selectedPatchFourierCoord, torusFirstStepModeCoordinates]
  have hwhite (i : Fin (r+1)) (k : Fin (p i)) : whiteVertex ((S i).white k) ∈ W := by
    have h := (vacuumPlanarOuterPatch_fits_iff L M (inputs i) W).mpr (hW i)
      (firstTreePatchWhitePosition_mem (S i) k)
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp h
    have e : firstTreePatchVertexEquiv (whiteVertex ((S i).white k)) =
        firstTreePatchWhitePosition (S i) k := rfl
    exact (firstTreePatchVertexEquiv.injective (he.trans e.symm)) ▸ hv
  have hblack (i : Fin (r+1)) (k : Fin (p i)) : blackVertex ((S i).black k) ∈ W := by
    have hm : firstTreeOriginalSlotPosition (S i) (k,false) ∈ firstTreePatchSupport (S i) :=
      firstTreeOriginalSlotPosition_mem _ _
    have h := (vacuumPlanarOuterPatch_fits_iff L M (inputs i) W).mpr (hW i) hm
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp h
    have e : firstTreePatchVertexEquiv (blackVertex ((S i).black k)) =
        firstTreeOriginalSlotPosition (S i) (k,false) := rfl
    exact (firstTreePatchVertexEquiv.injective (he.trans e.symm)) ▸ hv
  have hCov : fast.submatrix b w = firstStepFamilyPatchOriginalCovariance S K z := by
    apply Matrix.ext
    intro i j
    let x := (S (firstTreePatchEnum p i).1).white (firstTreePatchEnum p i).2
    let y := (S (firstTreePatchEnum p j).1).black (firstTreePatchEnum p j).2
    change K.covariance.kernel z (s (loc (whiteVertex x)) - s (loc (blackVertex y))) =
      K.covariance.kernel z (selectedPatchFourierCoord (-y) - selectedPatchFourierCoord (-x))
    rw [hsite _ (hwhite _ _), hsite _ (hblack _ _),
      selectedPatchFourierCoord_sub_eq_mode, map_sub]
    rfl
  let U (i : Fin (r+1)) : GaussianExternalAlgebra J d := c i •
    (((firstSourceCombinedWord L M (inputs i)).map fun x =>
      ExteriorAlgebra.ι ℂ (firstTreePatchFullVector E (⟨i,x.1⟩,x.2))).prod)
  let R := gaussianExternalGeneratorMap (d := d) b w
  let Q := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap P
  let v (i : Fin (r+1)) (x : Fin (p i) × Bool) :=
    firstTreePatchVertexEquiv.symm (firstTreeOriginalSlotPosition (S i) x)
  have hvec (i : Fin (r+1)) (x : Fin (p i) × Bool) :
      R (firstTreePatchFullVector E (⟨i,x.1⟩,x.2)) = (V (v i x), F (V (v i x))) := by
    rcases x with ⟨k,t⟩
    have hidx := (firstTreePatchEnum p).apply_symm_apply ⟨i,k⟩
    cases t
    · have hv : v i (k,false) = blackVertex ((S i).black k) :=
        firstTreePatchVertexEquiv.symm_apply_apply (blackVertex ((S i).black k))
      rw [hv]
      apply Prod.ext
      · simp only [R, gaussianExternalGeneratorMap, LinearMap.prodMap_apply,
          firstTreePatchFullVector, Bool.false_eq_true, ite_false, gaussianGeneratorMap_white,
          w, V, blackVertex, ite_true]
        rw [hidx]
      · change E (⟨i,k⟩,false) = F (whiteVector (loc (blackVertex ((S i).black k))))
        simp only [E,
          firstStepFamilyPatchOriginalExternal, Bool.false_eq_true, ite_false,
          one_div, Complex.ofReal_inv, href, neg_sub_neg, F, one_mul,
          firstStepGaussianLinearGeneratorMap_white, A, hsite _ (hblack i k)]
        exact vacuumPlanar_twoColour_white _
    · have hv : v i (k,true) = whiteVertex ((S i).white k) :=
        firstTreePatchVertexEquiv.symm_apply_apply (whiteVertex ((S i).white k))
      rw [hv]
      apply Prod.ext
      · simp only [R, gaussianExternalGeneratorMap, LinearMap.prodMap_apply,
          firstTreePatchFullVector, ite_true, gaussianGeneratorMap_black,
          b, V, whiteVertex, Bool.false_eq_true, ite_false]
        rw [hidx]
      · change E (⟨i,k⟩,true) = F (blackVector (loc (whiteVertex ((S i).white k))))
        simp only [E, firstStepFamilyPatchOriginalExternal, ite_true, href, neg_sub_neg, F,
          firstStepGaussianLinearGeneratorMap_black, B, hsite _ (hwhite i k), one_mul]
        rw [vacuumPlanar_twoColour_black]
        apply Finset.sum_congr rfl
        intro j _
        rw [← neg_sub, heven]
        rfl
  have hin (i : Fin (r+1)) :
      ExteriorAlgebra.map R (U i) = ExteriorAlgebra.map (LinearMap.id.prod F)
        (vacuumPlanarWindowInput loc
          (fun Q => (-1 : ℂ)^Q.edges.card * c i) (vacuumPlanarOriginalOuterInput (inputs i))) := by
    simp only [U, map_smul, map_list_prod, List.map_map, Function.comp_def,
      ExteriorAlgebra.map_apply_ι, hvec]
    have hword := vacuumPlanarSpatial_outerWord_eq_original L M (inputs i)
      (fun x => (V x, F (V x)))
    simp only [List.map_map, Function.comp_def] at hword
    change c i • _ = _
    rw [show _ = _ from hword]
    simp only [vacuumPlanarWindowInput, map_smul, map_list_prod, List.map_map,
      Function.comp_def, ExteriorAlgebra.map_apply_ι, LinearMap.prod_apply, Function.prod,
      LinearMap.id_apply, V, smul_smul, mul_comm (c i)]
  change ExteriorAlgebra.map P (gaussianCovarianceJointCumulant
    (firstStepFamilyPatchOriginalCovariance S K z) U) = _
  rw [← hCov, ← gaussianCovarianceJointCumulant_naturality fast b w U,
    ← torusFirstStep_fastCumulant_naturality_of_external fast P]
  congr 1
  funext i
  rw [hin i, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  rfl

end TiltedIsing.Impl.RG.Packet3

