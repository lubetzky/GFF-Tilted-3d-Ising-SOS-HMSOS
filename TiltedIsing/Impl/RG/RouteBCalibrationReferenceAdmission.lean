-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationReferenceLaws
public import TiltedIsing.Impl.RG.RouteBCalibrationReferenceGeometry
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroBudget
import TiltedIsing.Impl.RG.RouteBCalibrationOrdinaryAdmission
import all TiltedIsing.Impl.RG.RouteBCalibrationPhysicalEndpoint

/-! # All-depth admission of the reference run -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The source-free restored run pays the ordinary endpoint and shell
table. A finite endpoint at a positive source radius on the full
reference run gives admission at the receiving radius and contact price
after decreasing its common source scale. -/
theorem packet9RouteBReference_admission_of_sourceFree_and_finiteEndpoint
    (A : AdaptedInfraredCutoffData) (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hV : V.PinnedViaUV (physicalNativeShellChart A))
    {κ b ρ E Cz Cs c₁ cΓ δ Cs₀ r : ℝ}
    (hb : 0 ≤ b) (hρ : 0 < ρ) (hE : 0 < E) (hCs : 0 < Cs)
    (hCs₀ : 0 ≤ Cs₀) (hr : 0 < r) :
    let D := physicalKernelChart A false
    let s := infraredScale D.shell 0
    let X := packet9RouteBReferenceAllOrderRun A band g c V hfin
    (∀ j, X.withoutSources.Admissible κ b ρ E Cz Cs c₁ cΓ 1 δ 0 j) →
    (∀ j e v, ‖c e v * packet7C3Density (physicalNativeShellChart A) g j
      (packet7C3Chirality (referenceLatticeOrientedFlavor (physicalNativeShellChart A) v))‖ ≤ Cs₀) →
    item5EndpointMass (Item5Expansion.positiveWords X.initial) κ b s r < ⊤ →
    ∃ scale : ℝ, 0 < scale ∧ scale ≤ 1 ∧ ∀ ell : ℝ, 0 < ell → ell ≤ scale →
      ∀ j, (X.routeBAllOrderScale ell).Admissible κ b ρ E Cz Cs c₁ cΓ 1 δ 0 j := by
  intro D s X hOrd hDensity hFinite
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hContact : ∀ j e v w, ‖X.source j e v w‖ ≤ Cs₀ := by
    intro j e v w
    let G := physicalNativeShellChart A
    change ‖(if v = w then c e.2 v * packet7C3Density G g j
      (packet7C3Chirality (referenceLatticeOrientedFlavor G v)) else 0)‖ ≤ Cs₀
    split_ifs
    · exact hDensity j e.2 v
    · simpa only [norm_zero] using hCs₀
  obtain ⟨hSym, hTrans⟩ := packet9RouteBReferenceAllOrderRun_initial_symmetry_and_translation
    A band g c V hfin hV
  refine X.routeBAllOrder_admission_of_sourceFree hCs hCs₀ hOrd
    (packet9RouteBReferenceAllOrderRun_initial_law A band g c V hfin) hSym hTrans ?_ hContact
  let F := item5EndpointMass (Item5Expansion.positiveWords X.initial) κ b s r
  let B := F.toReal + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let t := r / ρ
  have ht : 0 < t := div_pos hr hρ
  have htρ : ρ * t = r := by rw [mul_comm, div_mul_cancel₀ _ hρ.ne']
  have hAt : item5EndpointMass (Item5Expansion.positiveWords (X.routeBAllOrderScale t).initial)
      κ b s ρ ≤ ENNReal.ofReal B := by
    apply (allOrderEndpointMass_scaledRadius X ht.le).trans
    rw [htρ]
    change F ≤ ENNReal.ofReal B
    rw [← show ENNReal.ofReal F.toReal = F from ENNReal.ofReal_toReal hFinite.ne]
    exact ENNReal.ofReal_le_ofReal (by dsimp [B]; linarith)
  refine ⟨t * min 1 (E / B), mul_pos ht (lt_min one_pos (div_pos hE hB)), ?_⟩
  intro ell hell hle
  let q := ell / t
  have hq : 0 < q := div_pos hell ht
  have hqt : q * t = ell := div_mul_cancel₀ _ ht.ne'
  have hqLe : q ≤ min 1 (E / B) := (div_le_iff₀ ht).mpr (by simpa only [mul_comm t] using hle)
  have hNorm : ‖(q : ℂ)‖ = q := by simp [abs_of_pos hq]
  have hInitial : ((X.routeBAllOrderScale t).routeBAllOrderScale q).initial =
      (X.routeBAllOrderScale ell).initial := by
    funext e n a x
    simp only [Item5PrescribedExpansion.routeBAllOrderScale, ← mul_assoc, ← mul_pow,
      ← Complex.ofReal_mul, hqt]
  rw [← hInitial]
  refine ((X.routeBAllOrderScale t).routeBAllOrderScale_initial_mass_le q
    (hNorm.trans_le (hqLe.trans (min_le_left ..))) hb hs).trans ?_
  rw [hNorm]
  calc
    _ ≤ ENNReal.ofReal q * ENNReal.ofReal B := mul_le_mul' le_rfl hAt
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul hq.le]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hB).mp (hqLe.trans (min_le_right ..)))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
