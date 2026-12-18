-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDiagonalRepin
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWickLinearity

/-! # The signed lattice diagonal at zero source momentum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- After the first field is pinned, the source translation can be summed
inside the marked vertex of a signed diagonal colour. This uses the
absolute mass of the signed cumulant as a whole at that fixed colour. -/
theorem routeB_diagonalColor_tsum_eq_zeroTransfer_of_signedMass
    {p : Fin 2 → ℝ × ℝ} {r : ℕ}
    (g : JetKernelOneStepPairingData p) (d : JetKernelOneStepColorDatum r) (hd : d.external = 2)
    (U : SourceWord → Raw) (hU : PhysicalT2SourceCovariant p U) (J : JetKernel p)
    (root : Fin r) (e : CoefficientRgEdge) (i : Fin 2) :
    let V (t : Pt) := U [physicalT2ShiftEdge (-t) e]
    let K : Fin r → Raw := fun _ => U []
    let a : Fin 2 → JetLeg := fun l => (![jetBlackLabel i, jetWhiteLabel i] l, JetMultiIndex.zero)
    let x (u : Pt) : Fin 2 → Pt := ![0,u]
    let row (y : Fin 2 → Pt) :=
      sourceRGRawColorContraction g r d (fun v => if v = root then U [e] else U [])
        2 a (fun l => y l + anchor e)
    let Z := Fin (d.pairs + d.pairs) → JetLeg × Pt
    (∀ n b y, HasSum (fun t : Pt => V t n b y) (J.value n b y)) →
    Summable (fun y => ‖row y‖) →
    (∀ u : Pt, ∀ π : Equiv.Perm (Fin d.external), Summable fun v : Z × Pt =>
      ‖jetKernelOneStepInputProduct d.family
        (sourceRGRawMaskedInput d.family d.mask (Function.update K root (V v.2)))
        (jetKernelOneStepOccurrences v.1 (a ∘ Fin.cast hd ∘ π) (x u ∘ Fin.cast hd ∘ π)) *
        renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value v.1)‖) →
    (∑' y, row y) =
      ∑' u, sourceRGRawColorContraction g r d (Function.update K root J.value) 2 a (x u) := by
  classical
  intro V K a x row Z hJ hRow hMass
  have hRepin := routeB_diagonalColor_hasSum_repinned_of_covariant g d U hU root e i hRow
  have hProd : HasSum (fun y : Pt × Pt =>
      sourceRGRawColorContraction g r d (Function.update K root (V y.1)) 2 a (x y.2))
      (∑' y, row y) := by
    refine hRepin.congr_fun fun y => ?_
    apply congrArg (fun L => sourceRGRawColorContraction g r d L 2 a (x y.2))
    funext v
    by_cases hv : v = root
    · subst v
      simp [V]
    · simp [Function.update_of_ne hv, hv, K]
  have hSector (L : Fin r → Raw) (y : Fin 2 → Pt) :
      sourceRGRawColorContraction g r d L 2 a y =
        sourceRGRawColorContraction g r d L d.external (a ∘ Fin.cast hd) (y ∘ Fin.cast hd) := by
    have hSame (m : ℕ) (hm : m = 2)
        (F : (Fin m → JetLeg) → (Fin m → Pt) → ℂ) :
        sourceRGRawSector F 2 a y =
          sourceRGRawSector F m (a ∘ Fin.cast hm) (y ∘ Fin.cast hm) := by
      subst m
      rfl
    exact hSame d.external hd _
  have hV : (fun n b y => ∑' t : Pt, V t n b y) = J.value := by
    funext n b y
    exact (hJ n b y).tsum_eq
  have hFibre (u : Pt) :
      (∑' t : Pt, sourceRGRawColorContraction g r d (Function.update K root (V t)) 2 a (x u)) =
      sourceRGRawColorContraction g r d (Function.update K root J.value) 2 a (x u) := by
    simp only [hSector]
    have h := sourceRGRawColorContraction_update_tsum_of_signedMass g d root K V
      (a ∘ Fin.cast hd) (x u ∘ Fin.cast hd) (hMass u)
    change sourceRGRawColorContraction g r d
      (Function.update K root (fun n b y => ∑' t : Pt, V t n b y))
      d.external (a ∘ Fin.cast hd) (x u ∘ Fin.cast hd) = _ at h
    rw [hV] at h
    exact h.symm
  have hSwap := (Equiv.prodComm Pt Pt).hasSum_iff.mpr hProd
  rw [← hSwap.tsum_eq, hSwap.summable.tsum_prod]
  exact tsum_congr hFibre

/-- In the nonquadratic incoming sectors, preparing the singleton for
the next shell applies just the prescribed field normalization. -/
theorem Item5PrimitivePrefix.sourcePrepared_succ_singleton_of_degree_ne_two
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : CoefficientRgEdge)
    {n : ℕ} (hn : n ≠ 2) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    X.sourcePrepared (j+1) [e] n a x =
      ((1 + (X.history (j+1)).2)⁻¹) ^ (n/2) *
        orderedField (X.paired j) (X.sourcePrepared j) [e] n a x := by
  have hj : j+1 ≠ 0 := by omega
  simp only [Item5PrimitivePrefix.sourcePrepared, Item5PrimitivePrefix.sourcePrefix,
    KernelChart.sourceInput, KernelChart.sourceR, sourceRGRawNormalize, sourceLocal,
    liftBilinear, sourceRGRawSector, dite_eq_right hn, sourceRGRawAdd, sourceRGRawSub,
    ne_eq, not_false_eq_true, and_self, ite_true, eq_self, and_true, hj,
    Item5PrimitivePrefix.state, KernelChart.z, Fin.val_last, sub_self, add_zero]

end TiltedIsing.Impl.RG.Packet3
