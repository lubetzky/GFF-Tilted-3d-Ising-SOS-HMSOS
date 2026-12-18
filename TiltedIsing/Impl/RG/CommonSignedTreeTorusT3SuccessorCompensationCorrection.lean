-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalNativeEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsInitialRoot
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2FirstAction
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRescaledGram
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.JetKernelReadoutBound
import TiltedIsing.Impl.RG.JetKernelReadoutChart
import TiltedIsing.Impl.RG.JetKernelTreeSeriesAlgebra
import Mathlib.Tactic

/-! # Separate spatial weights through the fixed-scale UV correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal

private abbrev Root {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (j : ℕ) (I : Type) :=
  I ⊕ JetKernelTreeContractedRootIndex G j I

private def mapChildren {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (j : ℕ)
    {I J : Type} (f : I → J) : Root G j I → Root G j J
  | .inl i => .inl (f i)
  | .inr (.inl (d, i)) => .inr (.inl (d, f i))
  | .inr (.inr ⟨n, d, child⟩) => .inr (.inr ⟨n, d, f ∘ child⟩)

private theorem pureCompensationRoot {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p)
    (j : ℕ) (J B : JetKernel p) (ζ : ℂ) (t : Root G j Bool)
    (ht : ¬ RootHasChild G j (· = true) t) :
    let u := mapChildren G j (fun _ : Bool => ()) t
    mapChildren G j (fun _ : Unit => false) u = t ∧
      untrimmedRootTerms G j (fun i : Bool => if i then B else J) ζ t =
        untrimmedRootTerms G j (fun _ : Unit => J) ζ u := by
  intro u
  have eqFalse (i : Bool) (hi : i ≠ true) : i = false := by
    cases i
    · rfl
    · exact (hi rfl).elim
  rcases t with i | (⟨d, i⟩ | ⟨n, d, child⟩)
  · have hi := eqFalse i ht
    subst i
    exact ⟨rfl, rfl⟩
  · have hi := eqFalse i ht
    subst i
    exact ⟨rfl, rfl⟩
  · have hchild (i : Fin (n + 2)) : child i = false :=
      eqFalse _ (fun hi => ht ⟨i, hi⟩)
    rw [show child = fun _ => false from funext hchild]
    exact ⟨rfl, rfl⟩

/-- The canonical signed shell contraction preserves a two-weight split.
Pure compensating roots are estimated at the fixed exponent. Roots with
a cold bare child are charged once to the bare input at the working
exponent, using the same pairing and divisor as the pure roots. -/
theorem shellIntegration_split_of_twoWeights {p : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (j : ℕ) (J B : JetKernel p)
    {κ κFixed ρ s c₁ cΓ b x : ℝ} (hκ : κ ≤ κFixed)
    (PF : JetKernelTreeShellControl (g j) κFixed s c₁ cΓ) (hκ₀ : 0 ≤ κ)
    (hρ : 0 < ρ) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hJ : J.normAt κFixed ρ s ≤ ENNReal.ofReal b)
    (hB : B.normAt κ ρ s ≤ ENNReal.ofReal x)
    (hsmall : (c₁ / cΓ) * (b + x) ≤ 1) :
    let C := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2
    ∃ J' B' : JetKernel p,
      ((jetKernelCanonicalIntegration g).integration j (J.add B)).normalize ζ = J'.add B' ∧
      J'.normAt κFixed ρ (s / 2) ≤ ENNReal.ofReal ((6 + C) * b) ∧
      B'.normAt κ ρ (s / 2) ≤ ENNReal.ofReal ((8 + C) * x) := by
  intro C
  classical
  let G := jetKernelCanonicalIntegration g
  let K (i : Bool) := if i then B else J
  let T := untrimmedRootTerms G j K ζ
  let U := untrimmedRootTerms G j (fun _ : Unit => J) ζ
  let cold : Set (Root G j Bool) := {t | RootHasChild G j (· = true) t}
  have hs : 0 ≤ s := PF.scale_pos.le
  have hκJ := (J.normAt_le_of_spatialWeight_le hs hκ).trans hJ
  have hK : (∑' i, rootNorm (K i) κ ρ s) ≤ ENNReal.ofReal (b + x) := by
    rw [tsum_fintype, Fintype.sum_bool, ENNReal.ofReal_add hb hx]
    simpa [K, rootNorm, add_comm] using add_le_add hκJ hB
  have hmark : (∑' i : {i : Bool // i = true}, rootNorm (K i.val) κ ρ s) ≤
      ENNReal.ofReal x := by
    letI : Unique {i : Bool // i = true} :=
      ⟨⟨⟨true, rfl⟩⟩, fun i => Subtype.ext i.property⟩
    rw [tsum_fintype, Fintype.sum_unique]
    exact hB
  let P := PF.shrinkSpatialExponent hκ₀ hκ
  have hMixed : (∑' t : cold, (T t.val).normAt κ ρ (s / 2)) ≤ ENNReal.ofReal ((8 + C) * x) :=
    untrimmedRootTerms_restrictedMass_of_shellControl g j P hρ ζ hζ hreserve
      (· = true) K (b + x) x (add_nonneg hb hx) hx hK hmark hsmall
  have hJsmall : (c₁ / cΓ) * b ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx)
      (div_nonneg PF.line_pos.le PF.gram_pos.le)).trans hsmall
  have hU : (∑' t, (U t).normAt κFixed ρ (s / 2)) ≤ ENNReal.ofReal ((6 + C) * b) :=
    (untrimmedRootTerms_of_shellControl g j PF hρ ζ hζ hreserve (fun _ : Unit => J)
      b hb (by simpa [rootNorm] using hJ) hJsmall).1
  let f (t : (coldᶜ : Set (Root G j Bool))) := mapChildren G j (fun _ : Bool => ()) t.val
  have hf (t : (coldᶜ : Set (Root G j Bool))) :=
    pureCompensationRoot G j J B ζ t.val t.property
  have hInjective : Function.Injective f := by
    intro t t' he
    apply Subtype.ext
    exact (hf t).1.symm.trans ((congrArg (mapChildren G j (fun _ : Unit => false)) he).trans (hf t').1)
  have hPure : (∑' t : (coldᶜ : Set (Root G j Bool)), (T t.val).normAt κFixed ρ (s / 2)) ≤
      ENNReal.ofReal ((6 + C) * b) := by
    have hTerm (t : (coldᶜ : Set (Root G j Bool))) : T t.val = U (f t) := (hf t).2
    simp_rw [hTerm]
    exact (ENNReal.tsum_comp_le_tsum_of_injective hInjective
      (fun t => (U t).normAt κFixed ρ (s / 2))).trans hU
  have hSum : JetKernel.tsum K = J.add B := by
    apply JetKernel.ext_value
    funext n a y
    change (∑' i : Bool, (K i).value n a y) = _
    rw [tsum_fintype, Fintype.sum_bool]
    simp [K, JetKernel.add, add_comm]
  obtain ⟨hMass, hIntegration⟩ := untrimmedRootTerms_of_shellControl g j P hρ ζ hζ hreserve
    K (b + x) (add_nonneg hb hx) hK hsmall
  have hActual : JetKernel.tsum T = (G.integration j (J.add B)).normalize ζ := by
    simpa only [hSum] using hIntegration
  let UJ := fun t : (coldᶜ : Set (Root G j Bool)) => T t.val
  let UB := fun t : cold => T t.val
  refine ⟨JetKernel.tsum UJ, JetKernel.tsum UB, ?_, ?_, ?_⟩
  · rw [← hActual]
    apply JetKernel.ext_value
    funext n a y
    have hAbs := jetKernelTree_coefficient_summable_all T κ ρ (s / 2)
      hρ (half_pos PF.scale_pos) (hMass.trans_lt ENNReal.ofReal_lt_top) n a y
    change (∑' t, (T t).value n a y) =
      (∑' t : (coldᶜ : Set (Root G j Bool)), (T t.val).value n a y) +
        (∑' t : cold, (T t.val).value n a y)
    exact (hAbs.tsum_subtype_add_tsum_subtype_compl cold).symm.trans (add_comm _ _)
  · exact (JetKernel.tsum_normAt_le UJ κFixed ρ (s / 2)).trans hPure
  · exact (JetKernel.tsum_normAt_le UB κ ρ (s / 2)).trans hMixed

/-- The fixed-scale correction pays a pure compensating root at the
fixed spatial exponent. A root with a cold bare child is charged once
to the bare mass at the working exponent. Both root sums use the actual
untrimmed signed integration of the same endpoint. -/
theorem physicalNativeUVBulkKernel_split_of_twoWeights
    (O : AdaptedInfraredCutoffData) (J B : JetKernel O.shell.p)
    {κ κFixed ρ c₁ cΓ b x : ℝ} (hκ : κ ≤ κFixed)
    (PF : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κFixed (infraredScale O.shell 0) c₁ cΓ)
    (hκ₀ : 0 ≤ κ)
    (hρ : 0 < ρ) (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hJ : J.normAt κFixed ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal b)
    (hB : B.normAt κ ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal x)
    (hsmall : (c₁ / cΓ) * (b + x) ≤ 1) :
    let C := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2
    let s := infraredScale (movingNativeChart O).shell 0
    ∃ J' B' : JetKernel O.shell.p,
      physicalNativeUVBulkKernel O (J.add B) = J'.add B' ∧
      J'.normAt κFixed ρ s ≤ ENNReal.ofReal ((6 + C) * b) ∧
      B'.normAt κ ρ s ≤ ENNReal.ofReal ((8 + C) * x) := by
  intro C sNative
  let s := infraredScale O.shell 0
  have hScale : sNative = s / 2 := by
    simp only [sNative, s, infraredScale, pow_zero, div_one]
    rfl
  have hNormalize (K : JetKernel O.shell.p) : K.normalize 1 = K := by
    apply JetKernel.ext_value
    funext n a y
    simp [JetKernel.normalize]
  have h := shellIntegration_split_of_twoWeights
    (fun _ => sourceRGShellPairing O (movingNativeCorrectionSymbol O)) 0 J B hκ PF hκ₀ hρ
    1 (by norm_num) (by simpa using hreserve) hb hx hJ hB hsmall
  rw [hScale]
  simpa only [hNormalize, physicalNativeUVBulkKernel] using h

/-- The mixed and pure corrections also give one bound in the working norm. -/
theorem physicalNativeUVBulkKernel_normAt_of_twoWeights
    (O : AdaptedInfraredCutoffData) (J B : JetKernel O.shell.p)
    {κ κFixed ρ c₁ cΓ b x : ℝ} (hκ : κ ≤ κFixed)
    (PF : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κFixed (infraredScale O.shell 0) c₁ cΓ)
    (hκ₀ : 0 ≤ κ)
    (hρ : 0 < ρ) (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hJ : J.normAt κFixed ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal b)
    (hB : B.normAt κ ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal x)
    (hsmall : (c₁ / cΓ) * (b + x) ≤ 1) :
    let C := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2
    (physicalNativeUVBulkKernel O (J.add B)).normAt κ ρ
        (infraredScale (movingNativeChart O).shell 0) ≤ ENNReal.ofReal ((6 + C) * b + (8 + C) * x) := by
  intro C
  obtain ⟨J', B', hEq, hJ', hB'⟩ :=
    physicalNativeUVBulkKernel_split_of_twoWeights O J B hκ PF hκ₀ hρ hreserve hb hx hJ hB hsmall
  let s := infraredScale (movingNativeChart O).shell 0
  have hs : 0 ≤ s := div_nonneg (movingNativeChart O).shell.dStar.property.le (by positivity)
  have hC : 0 ≤ C := by
    have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
      have h := jetKernelOneStep_le_self_constant 0
      norm_num at h
      linarith
    dsimp [C]
    positivity
  rw [hEq, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (J'.add_normAt_le B' κ ρ s hs).trans
    (add_le_add ((J'.normAt_le_of_spatialWeight_le hs hκ).trans hJ') hB')

/-- The first regular raw shell on the same history keeps the
split supplied by the UV correction. Its outgoing local readout
therefore has a component available at the fixed exponent. -/
theorem physicalT3_firstRaw_split_of_twoWeights
    (A : AdaptedInfraredCutoffData) (V J B : JetKernel A.shell.p)
    (hV : V = J.add B) {κ κFixed ρ c₁ cΓ b x : ℝ} (hκ : κ ≤ κFixed) (hκ₀ : 0 ≤ κ)
    (hρ : 0 < ρ) (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hsmall : (c₁ / cΓ) * (b + x) ≤ 1) :
    let D := physicalNativeShellChart A
    let s := infraredScale D.shell 0
    let g := fun j => sourceRGShellPairing D (PhysicalT2BulkHistory.shells A V j)
    let C := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2
    JetKernelTreeShellControl (g 0) κFixed s c₁ cΓ →
    J.normAt κFixed ρ s ≤ ENNReal.ofReal b →
    B.normAt κ ρ s ≤ ENNReal.ofReal x →
    ∃ J' B' : JetKernel A.shell.p,
      PhysicalT2BulkHistory.raw A V 0 = J'.add B' ∧
      J'.normAt κFixed ρ (infraredScale D.shell 1) ≤ ENNReal.ofReal ((6 + C) * b) ∧
      B'.normAt κ ρ (infraredScale D.shell 1) ≤ ENNReal.ofReal ((8 + C) * x) := by
  intro D s g C PF hJ hB
  have hIn : PhysicalT2BulkHistory.input A V 0 = V :=
    physicalT2_firstInput A V _
  have hRaw := PhysicalT2BulkHistory.raw_eq A V 0
  change PhysicalT2BulkHistory.raw A V 0 =
    (jetKernelCanonicalIntegration g).integration 0 (PhysicalT2BulkHistory.input A V 0) at hRaw
  rw [hIn] at hRaw
  have hAction := congrArg ((jetKernelCanonicalIntegration g).integration 0) hV
  have hNormalize (K : JetKernel A.shell.p) : K.normalize 1 = K := by
    apply JetKernel.ext_value
    funext n a y
    simp [JetKernel.normalize]
  have hScale : infraredScale D.shell 1 = s / 2 := infraredScale_succ D.shell 0
  obtain ⟨J', B', hEq, hJ', hB'⟩ := shellIntegration_split_of_twoWeights g 0 J B hκ PF hκ₀ hρ 1
    (by norm_num) (by simpa using hreserve) hb hx hJ hB hsmall
  rw [hScale]
  exact ⟨J', B', (hRaw.trans hAction).trans ((hNormalize _).symm.trans hEq), hJ', hB'⟩

/-- The local jet of a split kernel spends the readout constant at the
fixed exponent only on the compensating contribution. The working
exponent enters only the constant multiplying the cold contribution. -/
theorem physicalT3_localReadout_norm_of_twoWeights (κFixed : ℝ) (hFixed : 0 < κFixed) :
    ∃ CFixed > (0 : ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κFixed →
      ∃ CWorking > (0 : ℝ), ∀ (p : Fin 2 → ℝ × ℝ) (J B : JetKernel p) (ρ s b x : ℝ),
        1 ≤ ρ → 0 < s → 0 ≤ b → 0 ≤ x →
        J.normAt κFixed ρ s ≤ ENNReal.ofReal b →
        B.normAt κ ρ s ≤ ENNReal.ofReal x →
        ‖jetFlowLocalEncode ((J.add B).localReadout s)‖ ≤
          (CFixed * b + CWorking * x) * ρ⁻¹ ^ 2 := by
  obtain ⟨CFixed, hCFixed, hReadFixed⟩ := jetLocalReadout_norm_bound κFixed hFixed
  refine ⟨CFixed, hCFixed, ?_⟩
  intro κ hκ hκFixed
  obtain ⟨CWorking, hCWorking, hReadWorking⟩ := jetLocalReadout_norm_bound κ hκ
  refine ⟨CWorking, hCWorking, ?_⟩
  intro p J B ρ s b x hρ hs hb hx hJ hB
  have hJFinite : J.FiniteAt κFixed ρ s := hJ.trans_lt ENNReal.ofReal_lt_top
  have hBFinite : B.FiniteAt κ ρ s := hB.trans_lt ENNReal.ofReal_lt_top
  have hJWorking : J.FiniteAt κ ρ s :=
    (J.normAt_le_of_spatialWeight_le hs.le hκFixed).trans_lt hJFinite
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  have hbRead :=
    (hReadFixed p J ρ s hρ hs hJFinite).trans (mul_le_mul_right hJ _)
  have hxRead :=
    (hReadWorking p B ρ s hρ hs hBFinite).trans (mul_le_mul_right hB _)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ CFixed * ρ⁻¹ ^ 2)] at hbRead
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ CWorking * ρ⁻¹ ^ 2)] at hxRead
  rw [hJWorking.localReadout_add hBFinite hκ hρ₀ hs s]
  change ‖jetFlowLocalEncode (J.localReadout s) + jetFlowLocalEncode (B.localReadout s)‖ ≤ _
  calc
    _ ≤ ‖jetFlowLocalEncode (J.localReadout s)‖ + ‖jetFlowLocalEncode (B.localReadout s)‖ :=
      norm_add_le _ _
    _ ≤ CFixed * ρ⁻¹ ^ 2 * b + CWorking * ρ⁻¹ ^ 2 * x :=
      add_le_add
        ((jetFlowLocalEncode_norm_le_magnitude _).trans
          ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbRead))
        ((jetFlowLocalEncode_norm_le_magnitude _).trans
          ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hxRead))
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3

