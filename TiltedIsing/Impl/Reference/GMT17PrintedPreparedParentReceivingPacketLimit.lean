-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPacketApproximation
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInteriorForms
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
import TiltedIsing.Impl.RG.JetKernelPlaneWaveReconstruction
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Passing to plane-wave tails in the prepared child test -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG Filter
open scoped ContDiff Topology

private theorem lowForm_tendsto_fixed_anchor
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) {R : ℝ} (n : ℕ)
    (hK : ∀ a : Fin (n + 2) → JetLeg,
      Summable fun z : RGAnchoredPositionTuple (n + 1) => ‖K.value (n + 2) a z.val‖)
    (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
    (ψ : ℕ → JetLowFamily R (n + 2))
    (hfirst : ∀ k a x, (ψ k).jetValue 0 a x = φ.jetValue 0 a x)
    (hlim : ∀ i a x, Tendsto (fun k => (ψ k).jetValue i a x) atTop (𝓝 (φ.jetValue i a x)))
    (hbound : ∀ (i : Fin (n + 1)) (a : JetLeg), ∃ B : ℝ,
      0 ≤ B ∧ ∀ k x, ‖(ψ k).jetValue i.succ a x‖ ≤ B) :
    Tendsto (fun k => K.lowForm n (ψ k)) atTop (𝓝 (K.lowForm n φ)) := by
  classical
  unfold JetKernel.lowForm
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro a _
  choose B hB hBa using fun i : Fin (n + 1) => hbound i (a i.succ)
  let M := ∏ i, B i
  let A (x : Fin (n + 2) → Position) := K.value (n + 2) a x * φ.jetValue 0 (a 0) (x 0)
  have hA : Summable fun x => ‖A x‖ := by
    simpa only [A, mul_one] using K.sectorForm_summable (n + 1) a (hK a)
      (fun x => φ.jetValue 0 (a 0) x) (hφ (a 0)) (fun _ => 1) 1 (by simp)
  apply tendsto_tsum_of_dominated_convergence (hA.mul_right M)
  · intro x
    exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => hlim i (a i) (x i))
  · exact Eventually.of_forall fun k x => by
      rw [Fin.prod_univ_succ, ← mul_assoc, norm_mul, norm_prod]
      rw [hfirst k]
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hBa i k (x i.succ)))
        (norm_nonneg _)

private theorem cellPackets_eq_of_densities {D : InfraredShellData} {j : ℕ}
    (b : Packet j) (α : Fin 4) (f : Momentum → ℂ) (hf : ContDiff ℝ ∞ f)
    (he : preparedParentCellDensity b = f) :
    preparedParentCellPacket D b α =
      JetLowFunction.ofSmoothDensity (chartCellSamplingRadius D j) α f hf := by
  subst f
  rfl

/-- Equality on all printed packets gives equality of conserving
symbols with first momentum interior. Each of the remaining momenta
may lie anywhere on the closed cell ball. -/
theorem printedPrepared_symbol_eq_of_cellPackets
    (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p} (n : ℕ)
    (hK : ∀ a : Fin (n + 2) → JetLeg,
      Summable fun z : RGAnchoredPositionTuple (n + 1) => ‖K.value (n + 2) a z.val‖)
    (hL : ∀ a : Fin (n + 2) → JetLeg,
      Summable fun z : RGAnchoredPositionTuple (n + 1) => ‖L.value (n + 2) a z.val‖)
    (he : ∀ b : Fin (n + 2) → Fin 4 → Packet j,
      K.lowForm n (fun i α => preparedParentCellPacket D (b i α) α) =
        L.lowForm n (fun i α => preparedParentCellPacket D (b i α) α))
    (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℂ)
    (hq : JetPhysicalCarrier p (chartCellSamplingRadius D j) α (fun i => ((q i).re, (q i).im)))
    (h0 : ‖q 0‖ < chartCellSamplingRadius D j) :
    K.symbol (n + 1) α (fun i => ((q i).re, (q i).im)) =
      L.symbol (n + 1) α (fun i => ((q i).re, (q i).im)) := by
  classical
  let R := chartCellSamplingRadius D j
  have hR := chartCellSamplingRadius_pos D j
  have hRπ := (chartCellSamplingRadius_lt D j).trans (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)
  have hqn (i : Fin (n + 2)) : ‖q i‖ ≤ R := by
    simpa only [← jetComplexCoordinates_norm, Complex.eta] using hq.1 i
  let k := jetSignedCoordinates (α 0) (q 0)
  have hk : momentumNorm k < R := by rwa [jetSignedCoordinates_euclidean_norm]
  have hkπ : ‖k‖ ≤ Real.pi := (momentumProductNorm_le k).trans (hk.le.trans hRπ.le)
  obtain ⟨r, hkr, hr⟩ := exists_between (max_lt hk hR)
  obtain ⟨u, hru, hu⟩ := exists_between hr
  obtain ⟨f, hf, hz, hone, hzero⟩ := jetLow_smoothCutoff r u
    ((le_max_right _ _).trans_lt hkr) hru (hu.trans hRπ)
  have hfs (v : Momentum) (hv : f v ≠ 0) : momentumNorm v < R := by
    by_contra! h
    exact hv (hzero _ (hu.le.trans h))
  have hfs' (v : Momentum) (hv : R < momentumNorm v) : f v = 0 :=
    hzero _ (hu.le.trans hv.le)
  let packet := preparedParentPacketOfCellDensity D hj f hf hfs
  let φ₀ := preparedParentCellPacket D packet (α 0)
  have hφexact : φ₀ = JetLowFunction.ofSmoothDensity R (α 0) f hf :=
    cellPackets_eq_of_densities packet _ f hf (preparedParentCellDensity_packetOfCellDensity D hj f hf hfs)
  have hφsub := JetLowFunction.ofSmoothDensity_jet_summable R (α 0) f hf hfs' hz
  have hφsum (m : JetMultiIndex) : Summable fun b : Position => ‖(φ₀.jet m).latticeValue b‖ :=
    hφexact ▸ hφsub m
  have hFT : jetLatticeFourier φ₀.latticeValue k = 1 := by
    rw [hφexact, JetLowFunction.ofSmoothDensity_latticeFourier R (α 0) f hf hfs' hz k hkπ]
    exact hone k ((le_max_left _ _).trans hkr.le)
  let fields := jetPlaneWaveProbeFields α q hqn φ₀
  let Φ := jetLowSelectLabels α fields
  let b (l : ℕ) (i : Fin (n + 2)) (β : Fin 4) : Packet j :=
    if β = α i then
      Fin.cases packet (fun i => preparedParentPlaneWavePacket D hj
        (jetSignedCoordinates (α i.succ) (q i.succ))
        (by rw [jetSignedCoordinates_euclidean_norm]; exact hqn _) l) i
    else ⟨0, contDiff_const, by simp⟩
  let Ψ (l : ℕ) : JetLowFamily R (n + 2) := fun i β => preparedParentCellPacket D (b l i β) β
  have hzeroPacket (β : Fin 4) (m : JetMultiIndex) (x : ℂ) :
      ((preparedParentCellPacket D (⟨0, contDiff_const, by simp⟩ : Packet j) β).jet m).value x = 0 := by
    rw [preparedParentCellPacket, JetLowFunction.ofSmoothDensity_jet_value _ _ _ _
      (preparedParentCellDensity_zero D hj _)]
    simp [preparedParentCellDensity, shellInverseFourierInterpolation]
  have hfirstJet (l : ℕ) (a : JetLeg) (x : Position) :
      (Ψ l).jetValue 0 a x = Φ.jetValue 0 a x := by
    rw [jetLowSelectLabels_jetValue]
    by_cases ha : a.1 = α 0
    · obtain ⟨β, m⟩ := a
      dsimp only at ha
      subst β
      simp [Ψ, b, JetLowFamily.jetValue, fields, jetPlaneWaveProbeFields, φ₀,
        JetLowFunction.latticeValue]
    · simpa [Ψ, b, JetLowFamily.jetValue, ha, jetShellSite] using hzeroPacket a.1 a.2 (jetShellSite x)
  have hconv (i : Fin (n + 2)) (a : JetLeg) (x : Position) :
      Tendsto (fun l => (Ψ l).jetValue i a x) atTop (𝓝 (Φ.jetValue i a x)) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [hfirstJet] using (tendsto_const_nhds (x := Φ.jetValue 0 a x))
    · rw [jetLowSelectLabels_jetValue]
      by_cases ha : a.1 = α i.succ
      · obtain ⟨β, m⟩ := a
        dsimp only at ha
        subst β
        simpa only [Ψ, b, JetLowFamily.jetValue, eq_self, ite_true, Fin.cases_succ, fields,
          jetPlaneWaveProbeFields, JetLowFunction.latticeValue, jetShellSite] using
          preparedParentPlaneWavePacket_jet_tendsto D hj (α i.succ) (q i.succ) (hqn i.succ) m
            (jetShellSite x)
      · simp [Ψ, b, JetLowFamily.jetValue, ha, hzeroPacket]
  have hbound (i : Fin (n + 1)) (a : JetLeg) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ l x, ‖(Ψ l).jetValue i.succ a x‖ ≤ B := by
    by_cases ha : a.1 = α i.succ
    · obtain ⟨β, m⟩ := a
      dsimp only at ha
      subst β
      obtain ⟨B, hB, hbound⟩ := preparedParentPlaneWavePacket_jet_bound D hj (α i.succ) (q i.succ)
        (hqn i.succ) m
      exact ⟨B, hB, fun l x => by
        simpa only [Ψ, b, JetLowFamily.jetValue, eq_self, ite_true, Fin.cases_succ, jetShellSite] using
          hbound l (jetShellSite x)⟩
    · refine ⟨0, le_rfl, fun l x => ?_⟩
      simpa [Ψ, b, JetLowFamily.jetValue, ha, jetShellSite] using
        le_of_eq (congrArg norm (hzeroPacket a.1 a.2 (jetShellSite x)))
  have hΦ := jetLowSelectLabels_summableFirst α fields hφsum
  have hKlim := lowForm_tendsto_fixed_anchor K n hK Φ hΦ Ψ hfirstJet hconv hbound
  have hLlim := lowForm_tendsto_fixed_anchor L n hL Φ hΦ Ψ hfirstJet hconv hbound
  have heq : K.lowForm n Φ = L.lowForm n Φ :=
    tendsto_nhds_unique (hKlim.congr fun l => he (b l)) hLlim
  change K.lowForm n (jetLowSelectLabels α (jetPlaneWaveProbeFields α q hqn φ₀)) =
    L.lowForm n (jetLowSelectLabels α (jetPlaneWaveProbeFields α q hqn φ₀)) at heq
  rw [K.lowForm_planeWaveProbe_eq_symbol n α q hqn hq φ₀ hφsum hR hRπ (fun m => hK _),
    L.lowForm_planeWaveProbe_eq_symbol n α q hqn hq φ₀ hφsum hR hRπ (fun m => hL _),
    hFT, one_mul, one_mul] at heq
  exact mul_left_cancel₀ (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (n + 2))) heq

end TiltedIsing.Impl.Reference.GMT17Printed
