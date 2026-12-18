-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSourcedReceiving
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorF54Mass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorMarkedPreparation
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2PreparedMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2EmittedDomination
import TiltedIsing.Impl.RG.RouteBReferenceDiagonalMarginal
import Mathlib.Tactic

/-! # Fixed-price sourced successor for the lattice prefix -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open PhysicalT3Successor

/-- The actual sourced lattice successor keeps the incoming field price.
The retained-leg count spends only `4/3` per output leg, and the halved
scale pays that loss and the near-unit field normalization. The singleton
bilinear is prepared using its remainder and local read. -/
theorem Item5PrimitivePrefix.routeB_positiveSectors_succ_of_fixedPrice
    (A : AdaptedInfraredCutoffData) (Q : Item5PrimitivePrefix (physicalKernelChart A false))
    (j : ℕ) {κ ρ Ci Cg Cp x : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hCi : 0 ≤ Ci) (hCg : 0 < Cg)
    (hGram : 4 * (Real.sqrt Cg / ρ) ≤ 1/4) (hSmall : 2 * (Ci/Cg) * x < 1)
    (hRatio : ‖(Q.history (j+1)).2‖ ≤ 1/96)
    (hF54 : ∀ B : SourceBilinearKernel, sourceBilinearMass κ (infraredScale A.shell j) B < ⊤ →
      sourceBilinearMass κ (infraredScale A.shell (j+1))
        (sourceBilinearF54Remainder (physicalNativeShellChart A) (j+1) B) < ⊤)
    (hG : let s := infraredScale A.shell j
      SourceMergerRowBounds (sourceRGRescaledPairing (Q.paired j) s) κ s Ci Cg Cp)
    (hCov : ∀ l, PhysicalT2SourceCovariant (physicalKernelChart A false).p (Q.sourcePrepared l))
    (hIncoming : ∀ {m : ℕ} (typ : Fin m → Fin 3),
      Summable (correctionSectorRow (Q.sourcePrepared j) typ κ ρ (infraredScale A.shell j)))
    (hOrd : (∑' z, correctionSectorRow (Q.sourcePrepared j) (Fin.elim0 : Fin 0 → Fin 3)
      κ ρ (infraredScale A.shell j) z) < x)
    {m : ℕ} (hm : 0 < m) (typ : Fin m → Fin 3) :
    Summable (correctionSectorRow (Q.sourcePrepared (j+1)) typ κ ρ
      (infraredScale A.shell (j+1))) := by
  let s := infraredScale A.shell j
  let t := infraredScale A.shell (j+1)
  let ζ := 1 + (Q.history (j+1)).2
  let B := Q.sourcePrepared j
  let W := orderedField (Q.paired j) B
  let L (w : SourceWord) := sourceRGRawNormalize ζ (W w)
  have hs : 0 < s := hG.scale_pos
  have ht : t = s/2 := infraredScale_succ A.shell j
  have htPos : 0 < t := by rw [ht]; exact half_pos hs
  have hζ : ‖ζ-1‖ ≤ 1/96 := by simpa only [ζ, add_sub_cancel_left] using hRatio
  have hW {n : ℕ} (col : Fin n → Fin 3) :
      Summable (correctionSectorRow W col κ (11*ρ/15) s) := by
    have hRoot := physicalT3_emittedEnvelope_summable_of_degreeReserve hG hCi hCg hρ hGram hSmall
      B (hCov j).norm_translate (fun _ => hIncoming) hOrd col
    exact (physicalT2_orderedField_mass_of_envelope hG hρ (by positivity) B B
      (hCov j).norm_translate hIncoming (fun _ _ _ _ => le_rfl) col hRoot).2.1
  have hL : Summable (correctionSectorRow L typ κ ρ t) := by
    rw [ht]
    exact (sector_normalize_halfScale_of_nearUnit W typ hκ.le hρ hs ζ hζ (hW typ)).1
  by_cases h₁ : m = 1
  · subst m
    let e : CoefficientRgEdge := (0,typ 0)
    have htyp : typ = fun _ => e.2 := funext fun i => congrArg typ (Subsingleton.elim i 0)
    have hMass : sourceBilinearMass κ s (bilinear e (W [e])) < ⊤ :=
      singletonBilinear_mass_finite_of_sector W ((hCov j).orderedField _) (typ 0)
        (by positivity) hs (hW (fun _ : Fin 1 => typ 0))
    let R := (physicalKernelChart A false).sourceR (j+1) e (W [e])
    have hRem : sourceBilinearMass κ t (bilinear e R) < ⊤ := by
      rw [show bilinear e R = sourceBilinearF54Remainder (physicalNativeShellChart A)
        (j+1) (bilinear e (W [e])) from physicalT2_sourceRemainder A j e (W [e])]
      exact hF54 _ hMass
    have hBi : sourceBilinearMass κ t (bilinear e (Q.sourcePrepared (j+1) [e])) < ⊤ := by
      have hPrepared : Q.sourcePrepared (j+1) [e] =
          sourceRGRawAdd (sourceRGRawNormalize ζ R) (sourceLocal e (Q.source (j+1) e)) := by
        have hJ : j+1 ≠ 0 := by omega
        funext f a y
        simp only [Item5PrimitivePrefix.sourcePrepared, Item5PrimitivePrefix.sourcePrefix,
          KernelChart.sourceInput, Item5PrimitivePrefix.state, KernelChart.z, Fin.val_last,
          eq_self, and_true, ζ, R, W, B]
        rw [ite_eq_left hJ, ite_eq_left True.intro]
      rw [hPrepared]
      exact physicalT2_bilinear_add e _ _ _ _
        (physicalT2_bilinear_normalize e R ζ κ t hRem) (physicalT2_localMass_finite e _ κ)
    have hTwo := (physicalT2_bilinearMass_iff_sector (hCov (j+1)) (typ 0) κ hρ htPos).mp hBi
    rw [← htyp] at hTwo
    refine physicalT2_sector_ignore_two typ κ hρ.le htPos _ L ?_ hTwo hL
    intro w hw k hk a y
    cases w with
    | nil => simp at hw
    | cons u us =>
      have hu : us = [] := List.length_eq_zero_iff.mp (by simpa using hw)
      subst us
      exact Q.sourcePrepared_succ_singleton_of_degree_ne_two j u (by omega) a y
  · rw [physicalT2_sector_replace_positive typ κ ρ t _ L]
    · exact hL
    · intro w hw
      exact Q.routeB_sourcePrepared_succ_of_two_le_length j w (by omega)

/-- Once the ordinary cap and the shell pairing bounds hold at the
chosen prices, a positive-order seed of finite relative mass propagates
to all depths at those prices. The spatial cap is fixed before the
chart and the primitive prefix. -/
theorem routeB_allDepthPreparedSectors_of_fixedPrice :
    ∃ cap > (0 : ℝ),
      ∀ (A : AdaptedInfraredCutoffData) (Q : Item5PrimitivePrefix (physicalKernelChart A false))
        {κ ρ Ci Cg Cp x : ℝ},
      0 < κ → κ ≤ cap → 0 < ρ → 0 ≤ Ci → 0 < Cg →
      4 * (Real.sqrt Cg / ρ) ≤ 1/4 → 2 * (Ci/Cg) * x < 1 →
      (∀ j, ‖(Q.history (j+1)).2‖ ≤ 1/96) →
      (∀ j, let s := infraredScale A.shell j
        SourceMergerRowBounds (sourceRGRescaledPairing (Q.paired j) s) κ s Ci Cg Cp) →
      (∀ j, PhysicalT2SourceCovariant (physicalKernelChart A false).p (Q.sourcePrepared j)) →
      (∀ j,
        let row := correctionSectorRow (Q.sourcePrepared j) (Fin.elim0 : Fin 0 → Fin 3) κ ρ
          (infraredScale A.shell j)
        Summable row ∧ (∑' z, row z) < x) →
      (∀ {m : ℕ}, 0 < m → ∀ typ : Fin m → Fin 3,
        Summable (correctionSectorRow (Q.sourcePrepared 0) typ κ ρ (infraredScale A.shell 0))) →
      ∀ j {m : ℕ} (typ : Fin m → Fin 3),
        Summable (correctionSectorRow (Q.sourcePrepared j) typ κ ρ (infraredScale A.shell j)) := by
  obtain ⟨cap,hcap,hF54⟩ := uniformF54_mass_finite_succ
  refine ⟨cap,hcap,?_⟩
  intro A Q κ ρ Ci Cg Cp x hκ hκcap hρ hCi hCg hGram hSmall hRatio hG hCov hOrd hSeed j
  induction j with
  | zero =>
    intro m typ
    cases m with
    | zero =>
      have h : typ = Fin.elim0 := funext fun i => i.elim0
      simpa only [h] using (hOrd 0).1
    | succ m => exact hSeed (Nat.succ_pos m) typ
  | succ j ih =>
    intro m typ
    cases m with
    | zero =>
      have h : typ = Fin.elim0 := funext fun i => i.elim0
      simpa only [h] using (hOrd (j+1)).1
    | succ m =>
      exact Item5PrimitivePrefix.routeB_positiveSectors_succ_of_fixedPrice A Q j hκ hρ hCi hCg hGram hSmall
        (hRatio j) (hF54 κ hκ hκcap (physicalNativeShellChart A) j) (hG j) hCov ih (hOrd j).2 (Nat.succ_pos m) typ

end TiltedIsing.Impl.RG.Packet3
