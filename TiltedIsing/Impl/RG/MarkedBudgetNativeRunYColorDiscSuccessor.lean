-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorSuccessor
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPreparedMass
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYSingletonDiscTests
import Mathlib.Tactic

/-! # The successor from the incoming disc bounds and signed receiving identities -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Packet3 Weak51 Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

private theorem p8YPrepared_succ_discMass_of_colorInvariant_and_receivingIdentity :
    ∃ cap > (0 : ℝ), ∀ (hT : T.IsMatched) (j : ℕ) {κ ρ c₁ cΓ : ℝ},
    0 < κ → κ ≤ cap → 0 < ρ →
    SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j) →
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let P (k : ℕ) := D.input (B.state k).1 (B.state k).2
    let V (k : ℕ) := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated k
    let s (k : ℕ) := infraredScale T.native.shell k
    let g := sourceRGPairing T.native T.shells j
    let ζ := T.prescription.normalization j
    let N : SourceWord → Raw := fun v n a x => T.signedLatticeReadout j n a x v.get
    (P j).FiniteAt κ ρ (s j) → (V j).FiniteAt κ ρ (s j) →
    (c₁ / cΓ * ((P j).normAt κ ρ (s j)).toReal ≤ 1 / 2) →
    (c₁ / cΓ * ((V j).normAt κ ρ (s j)).toReal ≤ 1 / 2) →
    ζ ≠ 0 →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5) →
    (∀ v, SourceRGRawExteriorField (B.sourcePrepared j v) ∧ SourceRGRawExteriorField (N v)) →
    (∀ {m : ℕ}, 0 < m → ∀ (e : Fin m → CoefficientRgEdge),
      (fun n a x => T.signedLatticeReadout (j+1) n a x e) =
        sourceRGRawNormalize ζ (orderedField g N (List.ofFn e))) →
    P8YColorInductionInvariantAt T j κ ρ →
    ∀ {m : ℕ}, 0 < m → ∀ e : Fin m → CoefficientRgEdge,
      let U := B.sourcePrepared (j+1) (List.ofFn e)
      let W : Raw := fun n α x => T.signedLatticeReadout (j+1) n α x e
      let mass (K : Raw) := Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (s (j+1)) 0 z * ‖K z.1 z.2.1 z.2.2‖
      mass U ∧ mass W ∧ SourceRGRawExteriorField U ∧ SourceRGRawExteriorField W := by
  obtain ⟨cap, hcap, hM⟩ := p8YPrepared_succ_discMass_of_untrimmed T
  refine ⟨cap, hcap, ?_⟩
  intro hT j κ ρ c₁ cΓ hκ hcap hρ H B D P V s g ζ N hP hV hPsmall hVsmall hζ hBranch hSelf
    hExt hRec hI m hm e U W mass
  have hPsmall' : (c₁ / cΓ) / 2 * ((P j).normAt κ ρ (s j)).toReal < 1 := by linarith
  have hVsmall' : (c₁ / cΓ) / 2 * ((V j).normAt κ ρ (s j)).toReal < 1 := by linarith
  have hPair : B.paired j = g := (p8YPhysical_state_of_isMatched T hT j).2
  have hInput₀ : B.sourcePrepared j [] = (P j).value := by
    simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput, P, D]
  obtain ⟨_, ⟨G⟩⟩ := H.1
  let l := List.ofFn e
  have hl : 0 < l.length := by simpa only [l, List.length_ofFn] using hm
  let K (g' : JetKernelOneStepPairingData T.native.shell.p) (A : SourceWord → Raw) (v : SourceWord) :=
    sourceRGRawNormalize ζ (orderedField g' A v)
  have hD := p8YNormalizedOrderedField_succ_discMass_of_colorInvariant T j H hρ hI l hl
    hP hV hPsmall' hVsmall' hζ hBranch hSelf hExt
  have hU := hD (B.sourcePrepared j) (Set.mem_insert _ _)
  have hN := hD N (Set.mem_insert_of_mem _ rfl)
  have hKE : K (B.paired j) (B.sourcePrepared j) l = K g (B.sourcePrepared j) l :=
    congrArg (fun f => K f (B.sourcePrepared j) l) hPair
  have hLE : K (B.paired j) N l = K g N l := congrArg (fun f => K f N l) hPair
  have hB (u) (hu : l = [u]) :
      sourceBilinearMass κ (s j) (bilinear u (K (B.paired j) (B.sourcePrepared j) l)) < ⊤ := by
    rw [hKE, hu]
    exact orderedField_singleton_incomingBilinearMass_of_discMass G hρ ζ hSelf hBranch u
      (P j) hP hPsmall (B.sourcePrepared j) hInput₀
      (by simpa [List.ofFn_succ] using (hI.2.1 (by omega : 0 < 1) ![u]).1)
  apply hM hT j hκ hcap hρ hm e hB
  · change mass (K (B.paired j) (B.sourcePrepared j) l)
    exact hKE.symm ▸ hU.1
  · change SourceRGRawExteriorField (K (B.paired j) (B.sourcePrepared j) l)
    exact hKE.symm ▸ hU.2
  · change mass (K (B.paired j) N l)
    exact hLE.symm ▸ hN.1
  · change SourceRGRawExteriorField (K (B.paired j) N l)
    exact hLE.symm ▸ hN.2
  · exact (hRec hm e).trans hLE.symm

private theorem p8YPrepared_succ_tested_of_colorInvariant_and_receivingIdentities :
    ∃ cap > (0 : ℝ), ∀ (hT : T.IsMatched) (j : ℕ) {κ ρ c₁ cΓ : ℝ},
    0 < κ → κ ≤ cap → 0 < ρ →
    SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j) →
    infraredScale T.native.shell j ≤ 1 →
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let P (k : ℕ) := D.input (B.state k).1 (B.state k).2
    let V (k : ℕ) := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated k
    let s (k : ℕ) := infraredScale T.native.shell k
    let g := sourceRGPairing T.native T.shells j
    let ζ := T.prescription.normalization j
    let N : SourceWord → Raw := fun v n a x => T.signedLatticeReadout j n a x v.get
    (P j).FiniteAt κ ρ (s j) → (V j).FiniteAt κ ρ (s j) →
    (c₁ / cΓ * ((P j).normAt κ ρ (s j)).toReal ≤ 1 / 2) →
    (c₁ / cΓ * ((V j).normAt κ ρ (s j)).toReal ≤ 1 / 2) →
    ζ ≠ 0 →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5) →
    (∀ v, SourceRGRawExteriorField (B.sourcePrepared j v) ∧ SourceRGRawExteriorField (N v)) →
    (∀ E n a x, AnalyticAt ℂ (fun A => T.runningSourceInput (j+1) E A n a x) 0) →
    (∀ {m : ℕ}, 0 < m → ∀ (e : Fin m → CoefficientRgEdge),
      (fun n a x => T.signedLatticeReadout (j+1) n a x e) =
        sourceRGRawNormalize ζ (orderedField g N (List.ofFn e))) →
    P8YColorInductionInvariantAt T j κ ρ →
    ∀ {m : ℕ}, 0 < m → ∀ (e : Fin m → CoefficientRgEdge)
      {n : ℕ}, 2 ≤ n → Even n → ∀ (φ : JetLowFamily Real.pi n),
    (∀ t a, ∀ᵐ q ∂(φ t a).spectralMeasure, q ∈ jetAdaptedLowRegion T.native (j+1)) →
    (∑ α, ∑' x, B.sourcePrepared (j+1) (List.ofFn e) n α x * ∏ t, φ.jetValue t (α t) (x t)) =
      ∑ α, ∑' x, T.signedLatticeReadout (j+1) n α x e * ∏ t, φ.jetValue t (α t) (x t) := by
  obtain ⟨cap, hcap, hS⟩ := p8YPrepared_singleton_tested_succ_of_nativeRecurrence_and_discReserves T
  refine ⟨cap, hcap, ?_⟩
  intro hT j κ ρ c₁ cΓ hκ hcap hρ H hs B D P V s g ζ N hP hV hPsmall hVsmall hζ hBranch hSelf
    hExt hAnalytic hRec hI m hm e n hn hEven φ hφ
  have hPsmall' : (c₁ / cΓ) / 2 * ((P j).normAt κ ρ (s j)).toReal < 1 := by linarith
  have hVsmall' : (c₁ / cΓ) / 2 * ((V j).normAt κ ρ (s j)).toReal < 1 := by linarith
  rcases m with _ | m
  · omega
  rcases m with _ | m
  · let u := e 0
    have he : e = ![u] := funext fun i => by fin_cases i; rfl
    have hl : List.ofFn e = [u] := by simp [he, List.ofFn_succ]
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := by
      obtain ⟨q,hq⟩ := hEven
      exact ⟨q-1, by omega⟩
    have h := hS hT j u hκ hcap hρ H hs hI hP hV hPsmall hVsmall hζ hBranch hSelf hExt
      hAnalytic (by simpa only [← he, ← hl] using hRec hm e) k φ hφ
    rw [hl, he]
    exact h
  · exact p8YPrepared_multi_tested_succ_of_colorInvariant_and_discReserves T hT j H
      hs hρ hI hP hV e hn hEven φ hφ hζ hPsmall' hVsmall' hBranch hSelf
      (fun a x => congrFun (congrFun (congrFun (hRec hm e) n) a) x)

/-- All outgoing root and position masses in the successor follow
from the two incoming disc bounds. The signed native recurrence also
determines the physical singleton contact at zero momentum. -/
theorem p8YColorInductionSuccessorAt_of_discReserves_and_nativeRecurrence :
    ∃ cap > (0 : ℝ), ∀ (hT : T.IsMatched) (j : ℕ) {κ ρ c₁ cΓ : ℝ},
    0 < κ → κ ≤ cap → 0 < ρ →
    SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j) →
    SourceRGShellBounds T.native (j+1) κ c₁ cΓ (T.shells (j+1)) →
    infraredScale T.native.shell j ≤ 1 → infraredScale T.native.shell (j+1) ≤ 1 →
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let P (k : ℕ) := D.input (B.state k).1 (B.state k).2
    let V (k : ℕ) := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated k
    let s (k : ℕ) := infraredScale T.native.shell k
    let g := sourceRGPairing T.native T.shells j
    let ζ := T.prescription.normalization j
    let N : SourceWord → Raw := fun v n a x => T.signedLatticeReadout j n a x v.get
    (∀ k, k = j ∨ k = j+1 → (P k).FiniteAt κ ρ (s k) ∧ (V k).FiniteAt κ ρ (s k)) →
    (c₁ / cΓ * ((P j).normAt κ ρ (s j)).toReal ≤ 1 / 2) →
    (c₁ / cΓ * ((V j).normAt κ ρ (s j)).toReal ≤ 1 / 2) →
    ζ ≠ 0 →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) →
    (Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5) →
    (sourceRGActionSetoid T.native (j+1)).r (P (j+1)) (V (j+1)) →
    (∀ E n a x, AnalyticAt ℂ (fun A => T.runningSourceInput (j+1) E A n a x) 0) →
    (∀ E : Finset CoefficientRgEdge, AnalyticAt ℂ (T.shellSource (E := E) (j+1)) 0) →
    (∀ v, SourceRGRawExteriorField (B.sourcePrepared j v) ∧ SourceRGRawExteriorField (N v)) →

    (P8YColorInductionInvariantAt T j κ ρ →
      ∀ {m : ℕ}, 0 < m → ∀ (e : Fin m → CoefficientRgEdge),
      (fun n a x => T.signedLatticeReadout (j+1) n a x e) =
        sourceRGRawNormalize ζ (orderedField g N (List.ofFn e))) →
    P8YColorInductionSuccessorAt T j κ ρ := by
  obtain ⟨cM, hcM, hM⟩ := p8YPrepared_succ_discMass_of_colorInvariant_and_receivingIdentity T
  obtain ⟨cS, hcS, hS⟩ := p8YPrepared_succ_tested_of_colorInvariant_and_receivingIdentities T
  refine ⟨min cM cS, lt_min hcM hcS, ?_⟩
  intro hT j κ ρ c₁ cΓ hκ hcap hρ H Hnext hs hsNext B D P V s g ζ N hOrd hPsmall hVsmall hζ
    hBranch hSelf hAction hAnalytic hShell hExt hRec
  obtain ⟨hP, hV⟩ := hOrd j (Or.inl rfl)
  obtain ⟨hP', hV'⟩ := hOrd (j+1) (Or.inr rfl)
  have hMs : κ ≤ cM := hcap.trans (min_le_left _ _)
  have hSs : κ ≤ cS := hcap.trans (min_le_right _ _)
  exact p8YColorInductionSuccessorAt_of_outgoing_fieldTests T hT j Hnext hsNext hρ
    hAction hP' hV' hAnalytic hShell
    (fun hI => hM hT j hκ hMs hρ H hP hV hPsmall hVsmall hζ hBranch hSelf hExt (hRec hI) hI)
    (fun hI => hS hT j hκ hSs hρ H hs hP hV hPsmall hVsmall hζ hBranch hSelf hExt hAnalytic (hRec hI) hI)

end TiltedIsing.Impl.RG
