-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldReceivingDeterminant
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldReceivingTranslation
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase

/-! # Translation of the alternating native receiving coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Translating the test word along with an exterior polynomial leaves
the test value unchanged. The dual coefficients cancel the translation
characters at each of the original test slots. -/
theorem physicalT3_uvFieldReceivingTest_map_translation
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) {d : ℕ}
    (z : Fin d → Fin 4 × Q[T]) (t : Q[T]) (P : Algebra G.modes) :
    physicalT3UVFieldReceivingTest G (fun i => ((z i).1, (z i).2+t))
        (ExteriorAlgebra.map (lastMode_gridTranslation Γ[T] G.grid t) P) =
      physicalT3UVFieldReceivingTest G z P := by
  let M := lastMode_gridTranslation Γ[T] G.grid t
  let z' (i : Fin d) := ((z i).1, (z i).2+t)
  have hL : (physicalT3UVFieldReceivingTest G z').comp (ExteriorAlgebra.map M).toLinearMap =
      physicalT3UVFieldReceivingTest G z := by
    apply ExteriorAlgebra.lhom_ext
    intro n
    apply AlternatingMap.ext
    intro v
    change physicalT3UVFieldReceivingTest G z'
      (ExteriorAlgebra.map M (ExteriorAlgebra.ιMulti ℂ n v)) =
        physicalT3UVFieldReceivingTest G z (ExteriorAlgebra.ιMulti ℂ n v)
    rw [ExteriorAlgebra.map_apply_ιMulti]
    by_cases hn : n = d
    · subst n
      rw [physicalT3_uvFieldReceivingTest_word, physicalT3_uvFieldReceivingTest_word]
      congr 1
      ext j i
      simp only [Matrix.of_apply, physicalT3_uvAssignedSiteFunctional_apply]
      exact physicalT3_uvAssignedSiteReadout_map_translation G (v j) (z i).1 (z i).2 t
    · rw [physicalT3_uvFieldReceivingTest_word_of_ne _ _ _ hn,
        physicalT3_uvFieldReceivingTest_word_of_ne _ _ _ hn]
  exact LinearMap.congr_fun hL P

/-- At every specified degree the determinant test of the native field
order returns the alternating image fibre in the chart's factorial
convention. This also identifies the fibre in degrees above the grid. -/
theorem physicalT3_uvFieldReceivingTest_nativeOrder
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k : ℕ)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    (n : ℕ) (z : Fin (n+2) → Fin 4 × Q[T]) :
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    let c (n : ℕ) (z : Fin (n+2) → Fin 4 × Q[T]) :=
      physicalT3UVFieldImageFibre F β ξ hT G S O cut r k o (n+2)
        (fun i => (z i).1) (fun i => (z i).2)
    physicalT3UVFieldReceivingTest G z
      (physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) -
        physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) • 1) =
      ((n+2).factorial : ℂ) * physicalT3UVFieldAlternatingImageFibre (c n) z := by
  intro X c
  let D := physicalNativeShellChart (movingNativeChart O)
  let v (n : ℕ) (y : Fin (n+2) → Fin 4 × Q[T]) :=
    ExteriorAlgebra.ιMulti ℂ (n+2) (fun i =>
      physicalT3SiteGenerator G D (((y i).1, JetMultiIndex.zero), (y i).2))
  let test := physicalT3UVFieldReceivingTest G z
  have hRead := physicalT3_uvNativeFieldOrder_eq_signedImageFibres F β ξ hT G S O cut r k o ho
  have hsum (j : ℕ) : (∑ α : Fin (j+2) → Fin 4, ∑ x : Fin (j+2) → Q[T],
      c j (fun i => (α i,x i)) • v j (fun i => (α i,x i))) =
      ∑ y, c j y • v j y := by
    rw [← (Equiv.arrowProdEquivProdArrow (Fin (j+2)) (fun _ => Fin 4)
      (fun _ => Q[T])).symm.sum_comp (fun y => c j y • v j y), Fintype.sum_prod_type]
    rfl
  have hRead' : physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) -
        physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) • 1 =
      ∑ j ∈ Finset.range (2*G.modes), ∑ y, c j y • v j y :=
    hRead.trans (Finset.sum_congr rfl fun j _ => hsum j)
  change test _ = _
  rw [hRead', map_sum]
  have hzero (j : ℕ) (hj : j ≠ n) :
      test (∑ y, c j y • v j y) = 0 := by
    simp only [map_sum, map_smul]
    apply Finset.sum_eq_zero
    intro y _
    have hz : test (v j y) = 0 :=
      physicalT3_uvFieldReceivingTest_word_of_ne G z _ (by omega)
    rw [hz, smul_zero]
  have hone : test (∑ y, c n y • v n y) =
      ((n+2).factorial : ℂ) * physicalT3UVFieldAlternatingImageFibre (c n) z :=
    physicalT3_uvFieldReceivingTest_imageWords G D z (c n)
  by_cases hn : n ∈ Finset.range (2*G.modes)
  · rw [Finset.sum_eq_single n (fun j _ hne => hzero j hne)
      (fun h => (h hn).elim), hone]
  · rw [Finset.sum_eq_zero (fun j hj => hzero j (fun h => hn (h ▸ hj))), ← hone]
    have hcap : 2 * G.modes < n + 2 := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    have hv (y : Fin (n+2) → Fin 4 × Q[T]) : v n y = 0 := by
      apply (monomialBasis G.modes).ext_elem
      intro I
      rw [map_zero]
      have hI : I.card ≤ 2 * G.modes := I.card_le_univ.trans_eq (Fintype.card_fin _)
      exact Reference.coord_ιMulti_eq_zero_of_card_ne _ (by omega)
    simp only [hv, smul_zero, Finset.sum_const_zero, map_zero]

/-- Translation invariance of the native connected polynomial determines
translation of the alternating signed image coefficients on the actual
member. The determinant test identifies the coefficients before the final
chart projection. -/
theorem physicalT3_uvAlternatingImageFibre_translate_on_member
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (hf : S.family = P.fast i)
    (hy : hf ▸ S.member = y) (r : ℝ) (hr : r ≠ 0) (k : ℕ)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    (n : ℕ) (z : Fin (n+2) → Fin 4 × Q[T]) (t : Q[T]) :
    let c (z : Fin (n+2) → Fin 4 × Q[T]) :=
      physicalT3UVFieldImageFibre F β ξ hT G S (P.O i y) (P.cut i) r k o (n+2)
        (fun a => (z a).1) (fun a => (z a).2)
    physicalT3UVFieldAlternatingImageFibre c (fun j => ((z j).1, (z j).2+t)) =
      physicalT3UVFieldAlternatingImageFibre c z := by
  intro c
  let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
  let field := physicalTorusUVSiteFieldLogOrder F β ξ hT G S (P.O i y) (P.cut i) r G.sites X 0 (k+1)
  let vac := physicalTorusUVSiteLogOrder F β ξ hT G S (P.O i y) (P.cut i) r G.sites X 0 (k+1)
  let V := field - vac • 1
  let proj := ExteriorAlgebra.map (lastMode_gridTranslation Γ[T] G.grid t)
  have hv : proj field = field :=
    physicalT3_uvNativeFieldOrder_map_translation_on_member P i y F β hβ ξ hξ hT G S hf hy r hr (k+1) t
  have hV : proj V = V := by simp only [V, map_sub, map_smul, map_one, hv]
  have hp := physicalT3_uvFieldReceivingTest_map_translation G z t V
  change physicalT3UVFieldReceivingTest G _ (proj V) = _ at hp
  rw [hV, physicalT3_uvFieldReceivingTest_nativeOrder F β ξ hT G S (P.O i y) (P.cut i) r k o ho n,
    physicalT3_uvFieldReceivingTest_nativeOrder F β ξ hT G S (P.O i y) (P.cut i) r k o ho n] at hp
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n+2))) hp

end TiltedIsing.Impl.RG.Packet3
