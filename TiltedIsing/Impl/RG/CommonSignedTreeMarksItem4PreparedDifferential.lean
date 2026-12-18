-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4LocalBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4DifferentialSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PrefixCoordinates

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4MovingNormalize
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveAddressEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineLocalAddresses
import Mathlib.Tactic

/-! # The incoming derivative at a positive shell in the previous field units -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Filter

private theorem item4_embedded_quartic (D : KernelChart) (j : ℕ) (q : ℂ) :
    D.embed j (jetFlowLocalDecode (0, 0, q)) = jetLocalQuartic D.p q := by
  apply JetKernel.ext_value
  funext n a x
  cases hD : D.loc <;>
    simp [KernelChart.embed, jetFlowLocalDecode, hD, JetKernel.add, JetKernel.localize,
      JetKernel.finSum, JetKernel.smul, jetLocalQuadratic, JetKernel.onsite]

/-- The old-unit input sum inserts a quadratic and a restored quartic.
The two kinetic addresses cancel in the signed sum.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_oldUnitInput_tsum_of_summable (D : KernelChart)
    (k : ℕ) (H : Hist (k + 1)) (K : KernelRoots D.p)
    (hK : ∀ n a z, Summable fun i => (K.term i).value n a z) :
    let c := (H (Fin.last (k + 1))).1
    let ζ := 1 + KernelChart.z H
    JetKernel.tsum (D.oldUnitRootInput H (K.insert (D.oldLocal H))).term =
      ((JetKernel.tsum K.term).add (D.embed (k + 1) ⟨c.1, c.2.1, 0⟩)).add
        (jetLocalQuartic D.p (ζ ^ 2 * c.2.2)) := by
  intro c ζ
  let A := D.oldLocal H
  let B := (D.kin (k + 1) (KernelChart.z H)).smul (-1)
  let C := (jetLocalQuartic D.p c.2.2).normalize ζ⁻¹
  have hs (U : KernelRoots D.p) (W : JetKernel D.p)
      (h : ∀ n a z, Summable fun i => (U.term i).value n a z) :
      ∀ n a z, Summable fun i => ((U.insert W).term i).value n a z := by
    intro n a z
    have h₁ : Summable (fun _ : Unit => W.value n a z) := (hasSum_fintype _).summable
    exact Summable.sum _ h₁ (h n a z)
  change JetKernel.tsum (((K.insert A).insert B).insert C).term = _
  rw [KernelRoots.insert_tsum_of_summable _ _ (hs _ _ (hs _ _ hK)),
    KernelRoots.insert_tsum_of_summable _ _ (hs _ _ hK),
    KernelRoots.insert_tsum_of_summable _ _ hK]
  have hC : C = jetLocalQuartic D.p (ζ ^ 2 * c.2.2) := oldUnitQuartic_eq _ _ _
  rw [hC]
  apply JetKernel.ext_value
  funext n a z
  simp only [A, B, KernelChart.oldLocal, JetKernel.add, JetKernel.smul]
  ring

/-- The affine line through a base point differentiates the visited
positive-shell history to the same primitive history direction. -/
theorem Item4Pencil.positiveHistory_hasDerivAt_line {D : KernelChart}
    (P : Item4Pencil D) {Qin : JetKernelTreeNormParameters} {J k : ℕ} (hk : k < J)
    (x v : Item4EndpointCoordinates D.p Qin J) :
    let a (y : Item4EndpointCoordinates D.p Qin J) := y.pencil P.activity P.relativeActivity P.ratio
    HasDerivAt
      (fun t : ℂ => (P.history + (a (x + t • v)).history) (k + 1))
      ((a v).history (k + 1)) 0 := by
  intro a
  let i : Fin J := ⟨k, hk⟩
  let W (y : Item4EndpointCoordinates D.p Qin J) := (P.activity : ℂ) • y.2.2.1.2 i
  have h (t : ℂ) :
      (P.history + (a (x + t • v)).history) (k + 1) =
        (P.history (k + 1) + W x) + t • W v := by
    simp only [Pi.add_apply, a, Item4EndpointCoordinates.pencil, Item4Coordinates.history,
      dite_eq_left hk, i, W, Prod.snd_add, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_add, add_assoc]
    have ht : (t • v).2.2.1.2 i = t • v.2.2.1.2 i := rfl
    rw [show (t • v).2.2.1.2 ⟨k, hk⟩ = t • v.2.2.1.2 ⟨k, hk⟩ from ht,
      smul_comm (P.activity : ℂ) t]
  rw [show (fun t : ℂ => (P.history + (a (x + t • v)).history) (k + 1)) =
    (fun t : ℂ => (P.history (k + 1) + W x) + t • W v) from funext h]
  rw [show (a v).history (k + 1) = W v by
    simp only [a, Item4EndpointCoordinates.pencil, Item4Coordinates.history, dite_eq_left hk, W, i, Pi.smul_apply]]
  simpa only [id_eq, one_smul] using
    ((hasDerivAt_id (0 : ℂ)).smul_const (W v)).const_add (P.history (k + 1) + W x)

/-- The signed old-unit input has the inherited fixed-trim derivative
and exactly two new local replacements. The derivative of the restored
quartic includes the variation of both factors of the incoming divisor. -/
theorem Item4Pencil.item4_oldUnitInput_hasDerivAt {D : KernelChart}
    (P : Item4Pencil D) {Qin Q : JetKernelTreeNormParameters} {J k : ℕ}
    (hk : k < J) (hs : Q.s = infraredScale D.shell (k + 1))
    (x v : Item4EndpointCoordinates D.p Qin J)
    (F : ℂ → JetKernelTreeFullSpace D.p Q) (dF : JetKernelTreeFullSpace D.p Q)
    (hF : HasDerivAt F dF 0) :
    let E := Item4EndpointCoordinates D.p Qin J
    let a (y : E) := y.pencil P.activity P.relativeActivity P.ratio
    let u (y : E) := (P.history + (a y).history) (k + 1)
    let quad (y : E) := D.embed (k + 1) ⟨(u y).1.1, (u y).1.2.1, 0⟩
    let quartic (y : E) := jetLocalQuartic D.p ((1 + (u y).2) ^ 2 * (u y).1.2.2)
    ∃ U : ℂ → JetKernelFiniteInputSpace D.p Q, ∃ dU : JetKernelFiniteInputSpace D.p Q,
      HasDerivAt U dU 0 ∧
      (∀ t, (U t).val = ((F t).val.add (quad (x + t • v))).add (quartic (x + t • v))) ∧
      dU.val = (dF.val.add (P.localInputVariation k x v false)).add
        (P.localInputVariation k x v true) := by
  intro E a u quad quartic
  obtain ⟨L, hL⟩ := D.item4Embed_exists_clm Q (k + 1) hs
  let ψ (t : ℂ) := x + t • v
  let w := (a v).history (k + 1)
  let q (t : ℂ) := (u (ψ t)).1.2.2
  let ζ (t : ℂ) := 1 + (u (ψ t)).2
  let q₀ := (u x).1.2.2
  let ζ₀ := 1 + (u x).2
  let A (t : ℂ) : JetFlowLocalVector := ((u (ψ t)).1.1, (u (ψ t)).1.2.1, 0)
  let B (t : ℂ) : JetFlowLocalVector := (0, 0, ζ t ^ 2 * q t)
  let dq := ζ₀ ^ 2 * w.1.2.2 + 2 * ζ₀ * q₀ * w.2
  let I := item4InputChartOfFull (p := D.p) Q
  have h := P.positiveHistory_hasDerivAt_line hk x v
  have hA : HasDerivAt A (w.1.1, w.1.2.1, 0) 0 :=
    h.fst.fst.prodMk (h.fst.snd.fst.prodMk (hasDerivAt_const 0 (0 : ℂ)))
  have hz : HasDerivAt ζ w.2 0 := h.snd.const_add _
  have hq : HasDerivAt q w.1.2.2 0 := h.fst.snd.snd
  have hζ₀ : ζ 0 = ζ₀ := by simp [ζ, ζ₀, ψ]
  have hq₀ : q 0 = q₀ := by simp [q, q₀, ψ]
  have hB₀ : HasDerivAt (fun t => ζ t ^ 2 * q t) dq 0 := by
    convert (hz.fun_pow 2).mul hq using 1
    simp only [hζ₀, hq₀, dq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hB : HasDerivAt B (0, 0, dq) 0 :=
    (hasDerivAt_const 0 (0 : Fin 2 → ℂ)).prodMk
      ((hasDerivAt_const 0 (0 : Fin 2 → Fin 2 → ℂ)).prodMk hB₀)
  refine ⟨fun t => (I (F t) + L (A t)) + L (B t),
    (I dF + L (w.1.1, w.1.2.1, 0)) + L (0, 0, dq), ?_, ?_, ?_⟩
  · exact ((I.hasFDerivAt.comp_hasDerivAt 0 hF).add
      (L.hasFDerivAt.comp_hasDerivAt 0 hA)).add (L.hasFDerivAt.comp_hasDerivAt 0 hB)
  · intro t
    change ((F t).val.add (L (A t)).val).add (L (B t)).val = _
    rw [hL, hL, show B t = (0, 0, ζ t ^ 2 * q t) from rfl, item4_embedded_quartic]
    rfl
  · change (dF.val.add (L (w.1.1, w.1.2.1, 0)).val).add (L (0, 0, dq)).val = _
    rw [hL, hL, item4_embedded_quartic]
    rfl

end TiltedIsing.Impl.RG.Packet3
