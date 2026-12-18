-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDiagonalCanonicalSymbol
public import TiltedIsing.Impl.RG.RouteBReferenceDiagonalRootedOrder
public import TiltedIsing.Impl.RG.RouteBReferenceDiagonalZeroFibre
public import TiltedIsing.Impl.RG.RouteBReferenceZeroTransferDisc
public import TiltedIsing.Impl.Reference.W4MarkedSymmetry

/-! # The two Route B diagonal order sums on one zero-transfer kernel -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference.Packet7R1

private theorem canonicalColor_of_repinned
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U : SourceWord → Raw) (J V : JetKernel p) (hOrd : U [] = V.value)
    (e : Fin 3) (i : Fin 2) (r : ℕ) (d : JetKernelOneStepColorDatum (r+1)) :
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel i]
    let a : Fin 2 → JetLeg := fun l => (α l, JetMultiIndex.zero)
    let F (y : Fin 2 → Pt) :=
      sourceRGRawColorContraction g (r+1) d (fun v => if v = 0 then U [(0,e)] else U [])
        2 a (fun l => y l + anchor (0,e))
    (d.external = 2 → (∑' y, F y) = ∑' u : Pt, sourceRGRawColorContraction g (r+1) d
      (Function.update (fun _ => U []) 0 J.value) 2 a ![0,u]) →
    (∑' y, F y) = (JetKernel.oneStepColorContraction g (r+1) d (markedKernel J V r)).symbol 1 α 0 := by
  classical
  intro α a F hRepin
  rw [← routeB_pinnedRawColor_eq_canonicalSymbol_at_zero]
  have hK : (fun v => (markedKernel J V r v).value) =
      Function.update (fun _ => U []) 0 J.value := by
    funext v
    rw [markedKernel_eq_ite, Function.update_apply]
    split_ifs
    · rfl
    · exact hOrd.symm
  rw [hK]
  by_cases hd : 2 = d.external
  · exact hRepin hd.symm
  · have hZero (W : Fin (r+1) → Raw) (x : Fin 2 → Pt) :
        sourceRGRawColorContraction g (r+1) d W 2 a x = 0 := by
      unfold sourceRGRawColorContraction sourceRGRawSector
      exact dite_eq_right hd
    simp only [a] at hZero
    simp only [F, a, hZero, tsum_zero]

private theorem diagonal_tsum_orderProd {A B : Type*} (F : A × B → ℂ) (h : Summable F) :
    (∑' a, ∑' b, F (a,b)) = ∑' b, ∑' a, F (a,b) := by
  calc
    _ = ∑' x, F x := h.tsum_prod.symm
    _ = ∑' x : B × A, F (x.2,x.1) := ((Equiv.prodComm B A).tsum_eq F).symm
    _ = _ := h.prod_symm.tsum_prod

private theorem diagonal_selfOrder_eq_canonical
    {D : KernelChart} (X : Item5PrimitivePrefix D) (k : ℕ) (e : Fin 3)
    (i : Fin 2) (J V : JetKernel D.p) :
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel i]
    let a : Fin 2 → JetLeg := fun l => (α l, JetMultiIndex.zero)
    let U := X.sourcePrepared k
    let g := X.paired k
    (∀ d : JetKernelOneStepCanonicalSelfIndex,
      let F (y : Fin 2 → Pt) :=
        sourceRGRawColorContraction g 1 d.datum (fun _ => U [(0,e)])
          2 a (fun l => y l + anchor (0,e))
      Summable (fun y => ‖F y‖) →
      (∑' y, F y) = (JetKernel.oneStepCanonicalSelf g d J).symbol 1 α 0) →
    Summable (fun z : (Fin 2 → Pt) × OrderedFieldRoot =>
      ‖orderedFieldRoot g U [(0,e)] z.2 2 a (fun l => z.1 l + anchor (0,e))‖) →
    X.diagonalOrdinaryOrder k (0,e) i 0 =
      (∑' x : Fin 2 → Pt, U [(0,e)] 2 a (fun l => x l + anchor (0,e))) +
      wickFibreValue g (markedKernel J V) α 0 0 := by
  intro α a U g hFibre hAbs
  let F (z : (Fin 2 → Pt) × JetKernelOneStepCanonicalSelfIndex) :=
    sourceRGRawColorContraction g 1 z.2.datum (fun _ => U [(0,e)])
      2 a (fun l => z.1 l + anchor (0,e))
  let E (z : (Fin 2 → Pt) × JetKernelOneStepCanonicalSelfIndex) :
      (Fin 2 → Pt) × OrderedFieldRoot := (z.1, .inr (.inl z.2))
  have hE : Function.Injective E := by
    intro z w h
    have h1 : z.1 = w.1 := congrArg (fun p : (Fin 2 → Pt) × OrderedFieldRoot => p.1) h
    have h2 : (Sum.inr (Sum.inl z.2) : OrderedFieldRoot) = Sum.inr (Sum.inl w.2) :=
      congrArg (fun p : (Fin 2 → Pt) × OrderedFieldRoot => p.2) h
    exact Prod.ext h1 (Sum.inl_injective (Sum.inr_injective h2))
  have hNorm : Summable (fun z => ‖F z‖) := by
    simpa only [Function.comp_def, E, F, orderedFieldRoot] using hAbs.comp_injective hE
  have hSwap : Summable (fun z : JetKernelOneStepCanonicalSelfIndex × (Fin 2 → Pt) => ‖F (z.2,z.1)‖) :=
    hNorm.prod_symm
  have hSum : (∑' z, F z) = ∑' d, (JetKernel.oneStepCanonicalSelf g d J).symbol 1 α 0 := calc
    (∑' z, F z) = ∑' z : JetKernelOneStepCanonicalSelfIndex × (Fin 2 → Pt), F (z.2,z.1) :=
      ((Equiv.prodComm (Fin 2 → Pt) JetKernelOneStepCanonicalSelfIndex).symm.tsum_eq F).symm
    _ = ∑' d, ∑' y, F (y,d) := hSwap.of_norm.tsum_prod
    _ = _ := tsum_congr fun d => hFibre d (hSwap.prod_factor d)
  have hSplit : X.diagonalOrdinaryOrder k (0,e) i 0 =
      (∑' x : Fin 2 → Pt, U [(0,e)] 2 a (fun l => x l + anchor (0,e))) + ∑' z, F z := by
    dsimp only [F, U, g, a, α]
    exact X.diagonalOrdinaryOrder_zero_eq_carry_add_self_of_summable k (0,e) i hAbs
  simp only [wickFibreValue, markedKernel, Fin.cases_zero]
  exact hSplit.trans (congrArg _ hSum)

private theorem diagonal_positiveOrder_eq_canonical
    {D : KernelChart} (X : Item5PrimitivePrefix D) (k : ℕ) (e : Fin 3)
    (i : Fin 2) (J V : JetKernel D.p) (r : ℕ) :
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel i]
    let a : Fin 2 → JetLeg := fun l => (α l, JetMultiIndex.zero)
    let U := X.sourcePrepared k
    let g := X.paired k
    let F (v : Fin (r+2)) (z : (Fin 2 → Pt) × JetKernelOneStepColorDatum (r+2)) :=
      sourceRGRawColorContraction g (r+2) z.2 (fun t => if t = v then U [(0,e)] else U [])
        2 a (fun l => z.1 l + anchor (0,e))
    (∀ d, Summable (fun y => ‖F 0 (y,d)‖) →
      (∑' y, F 0 (y,d)) =
        (JetKernel.oneStepColorContraction g (r+2) d (markedKernel J V (r+1))).symbol 1 α 0) →
    (∀ v, Summable (fun z => ‖F v z‖)) →
    X.diagonalOrdinaryOrder k (0,e) i (r+1) =
      ((r+1).factorial : ℂ)⁻¹ * wickFibreValue g (markedKernel J V) α 0 (r+1) := by
  classical
  intro α a U g F hFibre hAbs
  have hSum (v : Fin (r+2)) := (hAbs v).of_norm
  rw [X.diagonalOrdinaryOrder_succ_eq_root_of_summable k (0,e) i r hSum, tsum_mul_left]
  congr 1
  have hEq : Fin.cons (U [(0,e)]) (fun _ : Fin (r+1) => U []) =
      fun v : Fin (r+2) => if v = 0 then U [(0,e)] else U [] := by
    funext v
    refine Fin.cases ?_ (fun j => ?_) v <;> simp
  rw [hEq]
  change (∑' y, ∑' d, F 0 (y,d)) = _
  rw [diagonal_tsum_orderProd (F 0) (hSum 0)]
  simp only [wickFibreValue]
  exact tsum_congr fun d => hFibre d ((hAbs 0).prod_symm.prod_factor d)

/-- Once the prepared singleton has finite origin disc mass, the unary
and positive connected lattice orders have the canonical Fourier form
on a single zero-transfer kernel. The unary carry is kept separately. -/
theorem Item5PrimitivePrefix.diagonalOrdinaryOrders_eq_canonical_of_originDiscMass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (k : ℕ) (e : Fin 3)
    (hCov : PhysicalT2SourceCovariant D.p (X.sourcePrepared k))
    (hLaw : SourceLaw (fun u => X.sourcePrepared k [u.1]))
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl (X.paired k) κ s c₁ cΓ)
    (hs : s ≤ 1) (hρ : 0 < ρ)
    (V : JetKernel D.p) (hOrd : X.sourcePrepared k [] = V.value) (hV : V.FiniteAt κ ρ s)
    (hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖X.sourcePrepared k [(0,e)] z.1 z.2.1 z.2.2‖) :
    ∃ J : JetKernel D.p, J.FiniteAt κ ρ s ∧
      (∀ n a x, HasSum (fun t : Pt => X.sourcePrepared k [(selectedPatchFourierCoord t,e)] n a x)
        (J.value n a x)) ∧
      ∀ i : Fin 2,
        let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel i]
        let a : Fin 2 → JetLeg := fun l => (α l, JetMultiIndex.zero)
        let U := X.sourcePrepared k
        let g := X.paired k
        (Summable (fun z : (Fin 2 → Pt) × OrderedFieldRoot =>
          ‖orderedFieldRoot g U [(0,e)] z.2 2 a (fun l => z.1 l + anchor (0,e))‖) →
          X.diagonalOrdinaryOrder k (0,e) i 0 =
            (∑' x : Fin 2 → Pt, U [(0,e)] 2 a (fun l => x l + anchor (0,e))) +
            wickFibreValue g (markedKernel J V) α 0 0) ∧
        (∀ r : ℕ,
          (∀ v : Fin (r+2), Summable (fun z : (Fin 2 → Pt) × JetKernelOneStepColorDatum (r+2) =>
            ‖sourceRGRawColorContraction g (r+2) z.2 (fun t => if t = v then U [(0,e)] else U [])
              2 a (fun l => z.1 l + anchor (0,e))‖)) →
          X.diagonalOrdinaryOrder k (0,e) i (r+1) =
            ((r+1).factorial : ℂ)⁻¹ * wickFibreValue g (markedKernel J V) α 0 (r+1)) := by
  classical
  obtain ⟨J, hJ, hRead, hColour⟩ :=
    routeB_diagonalColours_zeroTransfer_of_originDiscMass (X.paired k) (X.sourcePrepared k)
      e hCov hLaw G hs hρ V hOrd hV hDisc
  refine ⟨J, hJ, hRead, ?_⟩
  intro i α a U g
  constructor
  · apply diagonal_selfOrder_eq_canonical X k e i J V
    intro d F hAbs
    have h := canonicalColor_of_repinned g U J V hOrd e i 0 d.datum
    have h' := h (fun hd => hColour 0 d.datum hd 0 i
      (by simpa only [F, Fin.eq_zero, ite_true] using hAbs))
    have hK : markedKernel J V 0 = fun _ => J := funext fun v => by
      rw [Fin.eq_zero v, markedKernel, Fin.cases_zero]
    simpa only [F, U, g, Fin.eq_zero, ite_true, JetKernel.oneStepCanonicalSelf, hK] using h'
  · intro r
    apply diagonal_positiveOrder_eq_canonical X k e i J V r
    intro d hAbs
    exact canonicalColor_of_repinned g U J V hOrd e i (r+1) d
      (fun hd => hColour (r+1) d hd 0 i hAbs)

end TiltedIsing.Impl.RG.Packet3
