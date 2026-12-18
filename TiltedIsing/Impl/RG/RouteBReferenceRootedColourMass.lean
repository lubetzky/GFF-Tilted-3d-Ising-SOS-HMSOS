-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDiagonalMarginal
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialEnvelope
import TiltedIsing.Impl.RG.DensityOrdinarySlot
public import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum

/-! # Joint signed mass after moving the lattice pin -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- A complete fixed-source majorant bounds the joint signed cumulant
over the shifted source and the internal occurrences. The old external
pin becomes the source-translation coordinate in an injective map to
the complete configuration. -/
theorem routeB_shiftedColour_summable_of_completeMajorant
    {p : Fin 2 → ℝ × ℝ} {r : ℕ}
    (g : JetKernelOneStepPairingData p) (d : JetKernelOneStepColorDatum r)
    (U : SourceWord → Raw) (hU : PhysicalT2SourceCovariant p U)
    (root : Fin r) (e : CoefficientRgEdge) (R : ℝ)
    (α : Fin d.external → JetLeg) (x : Fin d.external → Pt)
    (pin : Fin d.external) (hPin : x pin = 0) :
    let K : Fin r → Raw := fun _ => U []
    let A (w : Raw) := sourceRGRawMaskedInput d.family d.mask (Function.update K root w)
    let Z := Fin (d.pairs + d.pairs) → JetLeg × Pt
    Summable (jetKernelOneStepCompleteMajorant d.family g.value (A (U [e])) R (fun _ _ => 1)) →
    (∀ z : Z, ‖renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value z)‖ ≤
      jetKernelOneStepWickMajorant d.family (jetKernelOneStepCovariance g.value z) R) →
    Summable (fun v : Z × Pt =>
      ‖jetKernelOneStepInputProduct d.family (A (U [physicalT2ShiftEdge (-v.2) e]))
          (jetKernelOneStepOccurrences v.1 α x) *
        renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value v.1)‖) := by
  classical
  intro K A Z hMass hWick
  let shift (t : Pt) (a : JetLeg × Pt) := (a.1,a.2+t)
  let F (v : Z × Pt) := shift v.2 ∘ jetKernelOneStepOccurrences v.1 α x
  have hFinj : Function.Injective F := by
    intro v w h
    have ht : v.2 = w.2 := by
      have hAt := congrArg (fun η => (η (Fin.natAdd (d.pairs+d.pairs) pin)).2) h
      simpa only [F, Function.comp_apply, shift, jetKernelOneStepOccurrences,
        Fin.append_right, hPin, zero_add] using hAt
    apply Prod.ext _ ht
    funext i
    have hAt := congrFun h (Fin.castAdd d.external i)
    simp only [F, Function.comp_apply, shift, jetKernelOneStepOccurrences, Fin.append_left] at hAt
    have ha := congrArg (fun a : JetLeg × Pt => a.1) hAt
    have hb := congrArg (fun a : JetLeg × Pt => a.2) hAt
    dsimp only at ha hb
    rw [ht] at hb
    exact Prod.ext ha (add_right_cancel hb)
  refine (hMass.comp_injective hFinj).of_nonneg_of_le (fun _ => norm_nonneg _) fun v => ?_
  let t := v.2
  let e' := physicalT2ShiftEdge (-t) e
  let y := jetKernelOneStepOccurrences v.1 α x
  have he : physicalT2ShiftEdge t e' = e := by
    unfold e' physicalT2ShiftEdge selectedPatchFourierCoord
    apply Prod.ext
    · apply Prod.ext
      · simp only [Prod.fst_add, Prod.fst_neg]
        abel
      · simp only [Prod.snd_add, Prod.snd_neg, neg_neg]
        abel
    · rfl
  have hInput (i : Fin r) (b : Fin (d.family.words i).length → JetLeg)
      (z : Fin (d.family.words i).length → Pt) :
      ‖A (U [e]) i b (fun k => z k + t)‖ = ‖A (U [e']) i b z‖ := by
    unfold A sourceRGRawMaskedInput
    split_ifs
    · by_cases hi : i = root
      · subst i
        simpa only [Function.update_self, List.map_cons, List.map_nil, he] using
          hU.norm_translate t [e'] (d.family.words root).length b z
      · simpa only [Function.update_of_ne hi, K, List.map_nil] using
          hU.norm_translate t [] (d.family.words i).length b z
    · rfl
  have hProduct : ‖jetKernelOneStepInputProduct d.family (A (U [e])) (F v)‖ =
      ‖jetKernelOneStepInputProduct d.family (A (U [e'])) y‖ := by
    simp only [jetKernelOneStepInputProduct, norm_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact hInput i _ _
  have hCov : jetKernelOneStepCovariance g.value (fun i => F v (Fin.castAdd d.external i)) =
      jetKernelOneStepCovariance g.value v.1 := by
    ext i j
    simp only [jetKernelOneStepCovariance, F, Function.comp_apply, jetKernelOneStepOccurrences,
      Fin.append_left, shift]
    exact g.translate t _ _
  change ‖jetKernelOneStepInputProduct d.family (A (U [e'])) y *
      renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value v.1)‖ ≤ _
  rw [norm_mul]
  change _ ≤ jetKernelOneStepCompleteMajorant d.family g.value (A (U [e])) R (fun _ _ => 1) (F v)
  unfold jetKernelOneStepCompleteMajorant
  rw [one_mul]
  change _ ≤ ‖jetKernelOneStepInputProduct d.family (A (U [e])) (F v)‖ *
    jetKernelOneStepWickMajorant d.family
      (jetKernelOneStepCovariance g.value (fun i => F v (Fin.castAdd d.external i))) R
  refine (mul_le_mul_of_nonneg_left (hWick v.1) (norm_nonneg _)).trans_eq ?_
  have hW := congrArg (fun C => jetKernelOneStepWickMajorant d.family C R) hCov.symm
  exact congrArg₂ (· * ·) hProduct.symm hW

/-- The shell Gram bound and the fixed-source disc mass supply the
joint mass of each repinned diagonal colour. No absolute sum over
the individual pair matchings is taken across degrees. -/
theorem routeB_diagonalColor_tsum_eq_zeroTransfer_of_discMass
    {p : Fin 2 → ℝ × ℝ} {r : ℕ}
    (g : JetKernelOneStepPairingData p) (d : JetKernelOneStepColorDatum (r+1))
    (hd : d.external = 2) {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    (U : SourceWord → Raw) (hU : PhysicalT2SourceCovariant p U) (J V : JetKernel p)
    (hOrd : U [] = V.value) (hV : V.FiniteAt κ ρ s)
    (root : Fin (r+1)) (e : CoefficientRgEdge) (i : Fin 2)
    (hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U [e] z.1 z.2.1 z.2.2‖) :
    let a : Fin 2 → JetLeg := fun l => (![jetBlackLabel i, jetWhiteLabel i] l, JetMultiIndex.zero)
    let row (y : Fin 2 → Pt) :=
      sourceRGRawColorContraction g (r+1) d
        (fun v => if v = root then U [e] else U [])
        2 a (fun l => y l + anchor e)
    (∀ n b y, HasSum (fun t : Pt => U [physicalT2ShiftEdge (-t) e] n b y) (J.value n b y)) →
    Summable (fun y => ‖row y‖) →
    (∑' y, row y) =
      ∑' u : Pt, sourceRGRawColorContraction g (r+1) d
        (Function.update (fun _ => U []) root J.value) 2 a ![0,u] := by
  intro a row hJ hRow
  refine routeB_diagonalColor_tsum_eq_zeroTransfer_of_signedMass g d hd U hU J root e i
    hJ hRow ?_
  intro u π
  let R := Real.sqrt (cΓ*s)
  let pin := π.symm (Fin.cast hd.symm 0)
  let pos : Fin 2 → Pt := ![0,u]
  have hPin : (pos ∘ Fin.cast hd ∘ π) pin = 0 := by
    simp [pin, pos]
  refine routeB_shiftedColour_summable_of_completeMajorant g d U hU root e R
    (a ∘ Fin.cast hd ∘ π) (pos ∘ Fin.cast hd ∘ π) pin hPin ?_ ?_
  · rw [hOrd]
    exact sourceRGRawCompleteMajorant_of_finiteAt_children_and_markedDiscMass
      G hs hρ d root (fun _ => V) (fun _ _ => hV) (U [e]) hDisc R (Real.sqrt_nonneg _)
  · intro z
    letI := G.normedGroup
    letI := G.innerSpace
    have hEven (l : Fin (r+1)) : Even (d.family.words l).length := by
      rw [d.length]
      exact d.even l
    exact jetKernelOneStep_cumulant_le_majorant d.family hEven _
      (fun k => G.left (z (Fin.castAdd d.pairs k)))
      (fun k => G.right (z (Fin.natAdd d.pairs k))) R (Real.sqrt_nonneg _)
      (fun k l => G.gram _ _)
      (fun k => (G.left_bound _).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (pow_le_one₀ G.scale_pos.le hs)))
      (fun k => (G.right_bound _).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (pow_le_one₀ G.scale_pos.le hs)))

end TiltedIsing.Impl.RG.Packet3
