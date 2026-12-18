-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceExteriorTrim
public import TiltedIsing.Impl.RG.RouteBReferenceExteriorLocalAtom
public import TiltedIsing.Impl.Reference.PositionShellInstances
import TiltedIsing.Impl.Reference.PositionOrdinaryLogReadout
import all TiltedIsing.Impl.RG.RouteBReferenceReceiverExteriorAverage
import all TiltedIsing.Impl.Reference.PositionShellFinite

/-! # Conserved exterior reads of the actual plane shell branches -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

variable {I : Fin 2 → Type*} (L : NativePositionWordLabels I)
variable (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
variable (Y : NativePositionWords L) (a : ∀ m, NativePositionLocalLabel m → ℂ)
variable {f : ℕ} (α : Fin f → Bool × Bool) (p : Slots f 0 → Plane)

local notation "Labels" => nativePositionShellWordLabels L nativePositionLocalWordLabels
local notation "Rows" => nativePositionShellRowsP L nativePositionLocalWordLabels D g j Y a

/-- Summing the carried native shell branches reads the untrimmed carry
remainder with the outgoing divisor. -/
theorem packet9RouteB_nativeShellCarry_receiverSum
    (hp : ∑ k, p k = 0) (i : I 0)
    (β : ReceiverLegs (L.degree 0 i))
    (out : (nativePositionCarryTrim L i).Branch → ReceiverLegs (L.degree 0 i))
    (hColor : ∀ b k, (out b k).1 = (β k).1)
    (hm : ∀ k l, Integrable (fun x : Pos (L.degree 0 i) 0 => ‖x k - x l‖ ^ 2) (Y 0 i).variation) :
    (∑ b : (nativePositionCarryTrim L i).Branch,
      packet9RouteB_retainedCutReceiver D α p (out b)
        ((Labels).directions 0 (.carry i b)) (Rows 0 (.carry i b))) =
      (nativeDivisor D g (j+1))⁻¹ ^ (f/2) *
        packet9RouteB_retainedCutReceiver D α p β (L.directions 0 i) (Y 0 i) := by
  simpa only [nativePositionShellRowsP, nativePositionPlaneOutputDivisor_eq,
    nativePositionShellWordLabels, nativePositionShellCoefficients, nativePositionTrimFamily,
    ite_true, one_pow, one_smul] using
    (packet9RouteB_exterior_normalizedTrim_sum D (nativeDivisor D g (j+1))
      (nativePositionCarryTrim L i) (Y 0 i) β out hColor hm α p hp)

/-- No restored local contact contributes to the Taylor remainder of the
outgoing native shell. The statement includes the derivative atoms. -/
theorem packet9RouteB_nativeShellContact_receiverRemainder
    (l : NativePositionLocalLabel 0)
    (β : ReceiverLegs (nativePositionLocalWordLabels.degree 0 l)) :
    packet9RouteB_retainedCutReceiver D α p β
      ((Labels).directions 0 (.contact l)) (Rows 0 (.contact l)) = 0 := by
  classical
  unfold packet9RouteB_retainedCutReceiver
  split
  · simp only [nativePositionShellRowsP, nativePositionShellWordLabels, nativePositionShellCoefficients,
      nativePositionContactAtoms, receiverAlt_singleWord]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [packet9RouteB_receiverLocal_nativeAtom D l (a 0 l), sub_self, mul_zero, mul_zero]
  · rfl

/-- Summing the Taylor branches of one positively contracted native cut
reads its own untrimmed remainder with the outgoing divisor. -/
theorem packet9RouteB_nativeShellWick_receiverSum
    (hp : ∑ k, p k = 0) {r : ℕ} (t : NativePositionShellTuple I 0 r)
    (K : NativePositionRetainedSubset (fun k => L.degree _ (t k)) (fun k => L.colors _ (t k)))
    (hK : 0 < K.pairs) (β : ReceiverLegs K.degree)
    (out : (K.trim (fun k => L.directions _ (t k)) (nativePositionSourceDegree_le 0)).Branch →
      ReceiverLegs K.degree)
    (hColor : ∀ b k, (out b k).1 = (β k).1) :
    let trim := K.trim (fun k => L.directions _ (t k)) (nativePositionSourceDegree_le 0)
    let wick (b : trim.Branch) : NativePositionShellLabel L (C := NativePositionLocalLabel) 0 :=
      .wick r t K hK b
    let U := K.coefficient (nativePositionShellGeometryP D g j) 0
      (fun k => L.directions _ (t k)) nativePositionTupleSource
      (fun k => Y _ (t k)) (fun _ => 1) (((r+1 : ℕ) : ℂ)⁻¹)
    (∀ k l, Integrable (fun x : Pos K.degree 0 => ‖x k - x l‖ ^ 2) U.variation) →
    (∑ b : trim.Branch, packet9RouteB_retainedCutReceiver (n := K.degree) D α p (out b)
        (trim.directions b) (Rows 0 (wick b))) =
      (nativeDivisor D g (j+1))⁻¹ ^ (f/2) *
        packet9RouteB_retainedCutReceiver D α p β (K.directions (fun k => L.directions _ (t k))) U := by
  intro trim wick U hm
  have hRow (b : trim.Branch) : Rows 0 (wick b) =
      nativePositionTrimFamily (fun _ : Unit => trim) nativePositionTrimGeometryP
        (nativeDivisor D g (j+1)) (fun _ => U) ⟨(),b⟩ := by
    simp only [wick, nativePositionShellRowsP, nativePositionPlaneOutputDivisor_eq,
      nativePositionShellCoefficients, NativePositionRetainedSubset.trimmedCoefficient,
      nativePositionTupleSector_zero, ite_true, nativePositionTrimFamily, U, trim]
    rfl

  simp_rw [hRow]
  exact packet9RouteB_exterior_normalizedTrim_sum D (nativeDivisor D g (j+1))
    trim U β out hColor hm α p hp

/-- An ordinary native input tuple together with a positively contracted retained subset. -/
abbrev Packet9RouteBNativeOrdinaryCut (L : NativePositionWordLabels I) :=
  Σ r : ℕ, Σ t : NativePositionShellTuple I 0 r,
    {K : NativePositionRetainedSubset (fun k => L.degree _ (t k)) (fun k => L.colors _ (t k)) //
      0 < K.pairs}

private noncomputable abbrev cutTrim (L : NativePositionWordLabels I) (q : Packet9RouteBNativeOrdinaryCut L) :=
  q.2.2.val.trim (fun k => L.directions _ (q.2.1 k)) (nativePositionSourceDegree_le 0)

/-- The native untrimmed Wick coefficient with its ordinary logarithm factorial. -/
@[expose] noncomputable def packet9RouteB_nativeOrdinaryCutRow (L : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (Y : NativePositionWords L)
    (q : Packet9RouteBNativeOrdinaryCut L) : VM q.2.2.val.degree 0 :=
  q.2.2.val.coefficient (nativePositionShellGeometryP D g j) 0
    (fun k => L.directions _ (q.2.1 k)) (nativePositionTupleSource (m := 0) (r := q.1))
    (fun k => Y _ (q.2.1 k)) (fun _ => 1) (((q.1+1 : ℕ) : ℂ)⁻¹)

private noncomputable def shellBranchEquiv (L : NativePositionWordLabels I) :
    (Σ i : I 0, (nativePositionCarryTrim L i).Branch) ⊕
        ((Σ q : Packet9RouteBNativeOrdinaryCut L, (cutTrim L q).Branch) ⊕ NativePositionLocalLabel 0) ≃
      NativePositionShellLabel L (C := NativePositionLocalLabel) 0 := by
  let e : (Σ q : Packet9RouteBNativeOrdinaryCut L, (cutTrim L q).Branch) ≃
      (Σ r : ℕ, Σ t : NativePositionShellTuple I 0 r, NativePositionWickBranch L 0 t) :=
    (Equiv.sigmaAssoc fun r q => (cutTrim L ⟨r,q⟩).Branch).trans
      (Equiv.sigmaCongrRight fun r => Equiv.sigmaAssoc fun t K => (cutTrim L ⟨r,t,K⟩).Branch)
  exact (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr e (Equiv.refl _))).trans
    (positionShellLabelEquiv L (C := NativePositionLocalLabel) 0)

private theorem shellBranch_tsum (L : NativePositionWordLabels I)
    (read : NativePositionShellLabel L (C := NativePositionLocalLabel) 0 → ℂ)
    (hs : Summable read) :
    (∑' l, read l) = (∑' i : I 0, ∑' b : (nativePositionCarryTrim L i).Branch, read (.carry i b)) +
      ((∑' q : Packet9RouteBNativeOrdinaryCut L, ∑' b : (cutTrim L q).Branch,
        read (.wick q.1 q.2.1 q.2.2.val q.2.2.property b)) +
        ∑' l : NativePositionLocalLabel 0, read (.contact l)) := by
  let e := shellBranchEquiv L
  let readC (x : Σ i : I 0, (nativePositionCarryTrim L i).Branch) := read (.carry x.1 x.2)
  let readK (x : Σ q : Packet9RouteBNativeOrdinaryCut L, (cutTrim L q).Branch) :=
    read (.wick x.1.1 x.1.2.1 x.1.2.2.val x.1.2.2.property x.2)
  let readA (l : NativePositionLocalLabel 0) := read (.contact l)
  have hC : Summable readC := hs.comp_injective (e.injective.comp Sum.inl_injective)
  have hK : Summable readK := hs.comp_injective
    (e.injective.comp (Sum.inr_injective.comp Sum.inl_injective))
  have hA : Summable readA := hs.comp_injective
    (e.injective.comp (Sum.inr_injective.comp Sum.inr_injective))
  have hEq : read ∘ e = Sum.elim readC (Sum.elim readK readA) := by
    funext q
    rcases q with a | a | a <;> rfl
  calc
    (∑' l, read l) = ∑' l, (read ∘ e) l := (e.tsum_eq read).symm
    _ = ∑' l, Sum.elim readC (Sum.elim readK readA) l :=
      congrArg (fun h => ∑' l, h l) hEq
    _ = (∑' l, readC l) + ((∑' l, readK l) + ∑' l, readA l) :=
      (Summable.tsum_sum hC (hK.hasSum.sum hA.hasSum).summable).trans
        (congrArg ((∑' l, readC l) + ·) (Summable.tsum_sum hK hA))
    _ = _ := congrArg₂ (· + ·) hC.tsum_sigma
      (congrArg₂ (· + ·) hK.tsum_sigma rfl)

/-- Collapse the absolutely summable outgoing native remainder into one
carry sum and one positively contracted sum, with the outgoing field scale
applied once. Restored contact atoms disappear from this remainder. -/
theorem packet9RouteB_nativeShellReceiver_tsum_of_branches
    (hp : ∑ k, p k = 0)
    (out : ∀ l, ReceiverLegs ((Labels).degree 0 l))
    (hColor : ∀ l k, (out l k).1 = (Labels).colors 0 l k) :
    let test (l : NativePositionShellLabel L (C := NativePositionLocalLabel) 0) :=
      packet9RouteB_retainedCutReceiver D α p (out l) ((Labels).directions 0 l) (Rows 0 l)
    let baseLegs {n : ℕ} (colors : Fin n → Bool × Bool) : ReceiverLegs n :=
      fun k => (colors k, receiverJet [] (by decide))
    let C (i : I 0) := packet9RouteB_retainedCutReceiver D α p
      (baseLegs (L.colors 0 i)) (L.directions 0 i) (Y 0 i)
    let K (q : Packet9RouteBNativeOrdinaryCut L) := packet9RouteB_retainedCutReceiver D α p
      (baseLegs q.2.2.val.colors) (q.2.2.val.directions (fun k => L.directions _ (q.2.1 k)))
      (packet9RouteB_nativeOrdinaryCutRow L D g j Y q)
    Summable test →
    (∀ i k l, Integrable (fun x : Pos (L.degree 0 i) 0 => ‖x k - x l‖ ^ 2) (Y 0 i).variation) →
    (∀ q : Packet9RouteBNativeOrdinaryCut L, ∀ k l, Integrable
      (fun x : Pos q.2.2.val.degree 0 => ‖x k - x l‖ ^ 2) (packet9RouteB_nativeOrdinaryCutRow L D g j Y q).variation) →
    (∑' l, test l) = (nativeDivisor D g (j+1))⁻¹ ^ (f/2) * ((∑' i, C i) + (∑' q, K q)) := by
  intro test baseLegs C K hs hmC hmK
  rw [shellBranch_tsum L test hs]
  have hCarry (i : I 0) : (∑ b : (nativePositionCarryTrim L i).Branch, test (.carry i b)) = (nativeDivisor D g (j+1))⁻¹ ^ (f/2) * C i :=
    packet9RouteB_nativeShellCarry_receiverSum L D g j Y a α p hp i _
      (fun b => out (.carry i b)) (fun b k => hColor (.carry i b) k) (hmC i)
  have hWick (q : Packet9RouteBNativeOrdinaryCut L) : (∑ b : (cutTrim L q).Branch, test (.wick q.1 q.2.1 q.2.2.val q.2.2.property b)) =
      (nativeDivisor D g (j+1))⁻¹ ^ (f/2) * K q := by
    obtain ⟨r,t,K,hK⟩ := q
    exact packet9RouteB_nativeShellWick_receiverSum L D g j Y a α p hp t K hK _
      (fun b => out (.wick r t K hK b)) (fun b k => hColor (.wick r t K hK b) k) (hmK ⟨r,t,⟨K,hK⟩⟩)
  have hAtom (l : NativePositionLocalLabel 0) : test (.contact l) = 0 :=
    packet9RouteB_nativeShellContact_receiverRemainder L D g j Y a α p l (out (.contact l))
  have hCarry' (i : I 0) : (∑' b : (nativePositionCarryTrim L i).Branch, test (.carry i b)) =
      (nativeDivisor D g (j+1))⁻¹ ^ (f/2) * C i := (tsum_fintype _).trans (hCarry i)
  have hWick' (q : Packet9RouteBNativeOrdinaryCut L) :
      (∑' b : (cutTrim L q).Branch, test (.wick q.1 q.2.1 q.2.2.val q.2.2.property b)) =
      (nativeDivisor D g (j+1))⁻¹ ^ (f/2) * K q := (tsum_fintype _).trans (hWick q)
  simp_rw [hCarry', hWick', hAtom]
  simp [tsum_mul_left, mul_add]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
