-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedPairRelativeRoots
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldMass

/-! # Joint absolute mass with the first source pinned -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 Filter
open scoped Topology

/-- The relative field-root majorant controls all remaining source positions
with the first source at the origin and the receiving legs held fixed. -/
theorem packet9RouteB_orderedRelativeRoots_of_inputReserve
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s Ci Cg Cp ρ t x : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ)
    (hτ : Real.sqrt Cg / ρ ≤ 1 / 8) (ht : 0 < t) (hsmall : 2 * (Ci / Cg) * x < 1)
    (A : ℕ → ℝ) (hA : ∀ k, 0 ≤ A k) (hAs : Summable A) (hAx : (∑' k, A k) ≤ x)
    (U : SourceWord → Raw) (hCov : PhysicalT2SourceCovariant p U)
    (hSector : ∀ {l : ℕ} (typ : Fin l → Fin 3), Summable (correctionSectorRow U typ κ ρ s))
    (hInput : ∀ {l : ℕ} (typ : Fin l → Fin 3) k,
      let child := correctionRelativeSourceMass U (0 : Fin (k + 2)) typ κ s
      Summable child ∧
        ((ρ * Real.sqrt s) ^ (k + 2) / s ^ 2) * (∑' z, child z) ≤ t⁻¹ ^ l * A k)
    {m : ℕ} (c : Fin (m + 1) → Fin 3) (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    Summable (fun q : (Fin m → Pt) × (OrderedFieldRoot × (Fin (n + 2) → Pt)) =>
      ‖orderedFieldRoot g U (List.ofFn (fun i => (Fin.cons (α := fun _ => Pt) 0 q.1 i, c i)))
        q.2.1 (n + 2) a q.2.2‖) := by
  let I := (Fin m → Pt) × (OrderedFieldRoot × (Fin (n + 2) → Pt))
  let J := CorrectionRetainedWord (0 : Fin (n + 2)) (m + 1) × OrderedFieldRoot
  let w (q : I) : SourceWord :=
    List.ofFn (fun i => (Fin.cons (α := fun _ => Pt) 0 q.1 i, c i))
  let pin (q : I) := q.2.2 0
  let pack (q : I) : J :=
    ((⟨fun i => (a i, q.2.2 i - pin q), sub_self _⟩,
      fun j => selectedPatchFourierCoord (Fin.cons (α := fun _ => Pt) 0 q.1 j) - pin q), q.2.1)
  have hPack : Function.Injective pack := by
    intro u v h
    have hPin : pin u = pin v := by
      simpa [pack, selectedPatchFourierCoord] using congrArg (fun z : J => z.1.2 0) h
    refine Prod.ext (funext fun i => ?_) (Prod.ext (congrArg Prod.snd h) (funext fun i => ?_))
    · have hpos := congrArg (fun z : J => z.1.2 i.succ) h
      change selectedPatchFourierCoord (u.1 i) - pin u =
        selectedPatchFourierCoord (v.1 i) - pin v at hpos
      rw [hPin] at hpos
      have he := sub_left_injective hpos
      exact Prod.ext (by simpa [selectedPatchFourierCoord] using congrArg Prod.fst he)
        (by simpa [selectedPatchFourierCoord] using congrArg Prod.snd he)
    · have hpos := congrArg (fun z : J => (z.1.1.val i).2) h
      change u.2.2 i - pin u = v.2.2 i - pin v at hpos
      rw [hPin] at hpos
      exact sub_left_injective hpos
  have hs := G.scale_pos
  let C : ℝ := s ^ jetWordOrder a / (n + 2).factorial
  have hC : 0 < C := by dsimp [C]; positivity
  have hMass := (allWord_relativeFieldRoots_mass_le_of_inputReserve G hCi hCg hρ hτ ht hsmall
    A hA hAs hAx U hCov.norm_translate hInput c n).1
  apply (summable_mul_left_iff hC.ne').mp
  refine (hMass.comp_injective hPack).of_nonneg_of_le (fun _ => mul_nonneg hC.le (norm_nonneg _)) ?_
  intro q
  let f (e : CoefficientRgEdge) : CoefficientRgEdge :=
    (e.1 + selectedPatchFourierCoord (-pin q), e.2)
  have hw : List.ofFn (fun j => (selectedPatchFourierCoord ((pack q).1.2 j), c j)) =
      (w q).map f := by
    rw [show w q = _ from rfl, List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    apply Prod.ext
    · change selectedPatchFourierCoord
        (selectedPatchFourierCoord (Fin.cons (α := fun _ => Pt) 0 q.1 j) - pin q) = _
      ext <;> simp [selectedPatchFourierCoord, f, sub_eq_add_neg, add_comm]
    · rfl
  have hx : Prod.snd ∘ (pack q).1.1.val = fun i => q.2.2 i + -pin q :=
    funext fun i => sub_eq_add_neg _ _
  have hBound : ‖orderedFieldRoot g U (w q) q.2.1 (n + 2) a q.2.2‖ ≤
      vacuumPlanarCorrectionRootEnvelope g U (w q) (n + 2) a q.2.2 q.2.1 :=
    (allWord_orderedFieldRoot_limit_of_relativeSectors G hρ
      (l := pure ()) (fun _ => U) U U hCov.norm_translate hSector (fun _ _ _ _ _ => le_rfl)
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => tendsto_const_nhds)
      _ _ a q.2.2 q.2.1).1 ()
  change C * ‖orderedFieldRoot g U (w q) q.2.1 (n + 2) a q.2.2‖ ≤
    correctionRetainedWordWeight κ s (pack q).1 * _
  rw [hw, hx, vacuumPlanarCorrectionRootEnvelope_translate_of_input g U (-pin q) f
    (hCov.norm_translate (-pin q))]
  refine (mul_le_mul_of_nonneg_left hBound hC.le).trans ?_
  apply mul_le_mul_of_nonneg_right _ ((norm_nonneg _).trans hBound)
  unfold correctionRetainedWordWeight
  dsimp only [pack, C]
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _)))) (by positivity)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
