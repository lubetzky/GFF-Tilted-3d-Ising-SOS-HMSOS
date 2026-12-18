-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2PreparedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2PeriodizedReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2PacketTranslation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SecondOrdinaryMass
import Mathlib.Tactic

/-! # Two successive source reductions on one physical history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Weak51
open scoped ENNReal Topology

/-- The two marked contractions on the reference history have joint
absolute sums over ordered roots, every emitted field position and
relative source images. The input of the second estimate is the
measured carry. -/
theorem physicalT2_twoShellSourceMass_of_shellBudgets
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (R : PosWord → Raw)
    (B : SourceWord → Raw)
    {κ ρ x₀ x₁ Ci₀ Cg₀ Cp₀ Ci₁ Cg₁ Cp₁ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hCi₀ : 0 ≤ Ci₀) (hCg₀ : 0 < Cg₀)
    (hCi₁ : 0 ≤ Ci₁) (hCg₁ : 0 < Cg₁)
    (hτ₀ : Real.sqrt Cg₀ / ρ ≤ 1/8) (hτ₁ : Real.sqrt Cg₁ / (ρ/8) ≤ 1/8)
    (hSmall₀ : 2*(Ci₀/Cg₀)*x₀ < 1) (hSmall₁ : 2*(Ci₁/Cg₁)*x₁ < 1)
    (hB : ∀ (t : Pt) w n a z,
      ‖B (w.map (physicalT2ShiftEdge t)) n a (fun i => z i+t)‖ = ‖B w n a z‖) :
    let C := physicalKernelChart A false
    let D := physicalNativeShellChart A
    let u := PhysicalT2BulkHistory.state A V
    let carry := C.measuredSource u R (fun _ _ _ => 0)
    let U j := C.sourceInput (u j) (carry j).1 (carry j).2
    let g j := C.pair (u j).1
    let s := infraredScale C.shell 0
    let t := infraredScale C.shell 1
    let ζ := PhysicalT2BulkHistory.divisor A V 0
    SourceMergerRowBounds (sourceRGRescaledPairing (g 0) s) κ s Ci₀ Cg₀ Cp₀ →
    SourceMergerRowBounds (sourceRGRescaledPairing (g 1) t) κ t Ci₁ Cg₁ Cp₁ →
    (∀ B' : SourceBilinearKernel, sourceBilinearMass κ s B' < ⊤ →
      sourceBilinearMass κ (s/2) (sourceBilinearF54Remainder D 1 B') < ⊤) →
    1/2 ≤ ‖ζ‖ →
    PhysicalT2SourceCovariant C.p (U 0) →
    (∀ w n a z, ‖U 0 w n a z‖ ≤ ‖B w n a z‖) →
    (∀ {m : ℕ} (typ : Fin m → Fin 3), Summable (correctionSectorRow B typ κ ρ s)) →
    (∑' z, correctionSectorRow B (fun i : Fin 0 => i.elim0) κ ρ s z) < x₀ →
    (∃ y < x₁, 0 ≤ y ∧ (PhysicalT2BulkHistory.input A V 1).normAt κ (ρ/8) t ≤ ENNReal.ofReal y) →
    ∀ (j : ℕ), j < 2 → ∀ (Γ : AddSubgroup Pt) {k : ℕ} (e : Fin (k+1) → CoefficientRgEdge),
      let Y := (i : Fin k) → {f : CoefficientRgEdge //
        f.2 = (e i.succ).2 ∧ anchor f - anchor (e i.succ) ∈ Γ}
      let word (v : Y) := e 0 :: List.ofFn (fun i => (v i).val)
      ∀ d (a : Fin (d+2) → JetLeg),
        Summable (fun z : (OrderedFieldRoot × Y) × (Fin (d+2) → Pt) =>
          ‖orderedFieldRoot (g j) (U j) (word z.1.2) z.1.1 (d+2) a z.2‖) := by
  intro C D u carry U g s t ζ G₀ G₁ hF54 hζ hCov hDom hSector hOrd hOrd₁
  have ht : t = s/2 := infraredScale_succ C.shell 0
  have hM₀ {m : ℕ} (typ : Fin m → Fin 3) :=
    (physicalT2_emittedEnvelope_mass_of_sectors G₀ hCi₀ hCg₀ hρ hτ₀ hSmall₀ B hB
      (fun _ => hSector) hOrd typ).1
  have hW {m : ℕ} (typ : Fin m → Fin 3) : Summable
      (correctionSectorRow (orderedField (g 0) (U 0)) typ κ (ρ/4) s) :=
    (physicalT2_orderedField_mass_of_envelope G₀ hρ (by positivity) (U 0) B hB
      hSector hDom typ (hM₀ typ)).2.1
  have hMarks {m : ℕ} (hm : 0 < m) (typ : Fin m → Fin 3) :
      Summable (correctionSectorRow (U 1) typ κ (ρ/8) t) := by
    have h := physicalT2_preparedMarkedMass_of_firstShell A V R hκ
      (by positivity : 0 < ρ/4) hF54 hζ hCov hW hm typ
    rw [ht, show ρ/8 = ρ/4/2 by ring]
    exact h
  obtain ⟨y,hy,hy₀,hyN⟩ := hOrd₁
  let N := PhysicalT2BulkHistory.input A V 1
  have hK : N.FiniteAt κ (ρ/8) t := hyN.trans_lt ENNReal.ofReal_lt_top
  have hW₁ := physicalT2_ordinarySector_of_normAt N κ (show 0 ≤ ρ/8 by positivity) G₁.scale_pos hK
  let typ₀ : Fin 0 → Fin 3 := fun i => i.elim0
  have hRow : correctionSectorRow (U 1) typ₀ κ (ρ/8) t =
      correctionSectorRow (fun _ => N.value) typ₀ κ (ρ/8) t := by
    funext z
    unfold correctionSectorRow correctionRelativeSourceMass
    simp only [typ₀,List.ofFn_zero]
    rfl
  have hOrd₂ : (∑' z, correctionSectorRow (U 1) typ₀ κ (ρ/8) t z) < x₁ := by
    rw [hRow,hW₁.2]
    refine ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hyN).trans ?_).trans_lt hy
    exact (ENNReal.toReal_ofReal hy₀).le
  have hSector₁ {m : ℕ} (typ : Fin m → Fin 3) :
      Summable (correctionSectorRow (U 1) typ κ (ρ/8) t) := by
    cases m with
    | zero =>
      have htyp : typ = typ₀ := funext fun i => i.elim0
      rw [htyp,hRow]
      exact hW₁.1
    | succ m => exact hMarks (Nat.succ_pos _) typ
  have hCov₁ := physicalT2_secondInput_covariant A V R hCov
  have hM₁ {m : ℕ} (typ : Fin m → Fin 3) :=
    (physicalT2_emittedEnvelope_mass_of_sectors G₁ hCi₁ hCg₁ (by positivity : 0 < ρ/8)
      hτ₁ hSmall₁ (U 1) hCov₁.norm_translate (fun _ => hSector₁) hOrd₂ typ).1
  intro j hj Γ k e Y word d a
  interval_cases j
  · exact physicalT2_sourceImages_summable_of_envelope (g 0) (U 0) B
      (physicalT2_orderedRoot_norm_le_of_sectors G₀ hρ (U 0) B hB hSector hDom) hB
        hκ (by positivity) G₀.scale_pos Γ e (hM₀ _) d a
  · exact physicalT2_sourceImages_summable_of_envelope (g 1) (U 1) (U 1)
      (physicalT2_orderedRoot_norm_le_of_sectors G₁ (by positivity) (U 1) (U 1)
        hCov₁.norm_translate hSector₁ (fun _ _ _ _ => le_rfl)) hCov₁.norm_translate
        hκ (by positivity) G₁.scale_pos Γ e (hM₁ _) d a

end TiltedIsing.Impl.RG.Packet3
