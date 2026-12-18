-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomic
public import TiltedIsing.Impl.RG.ScalarMarked
public import TiltedIsing.Impl.RG.NativeLatticeInputs
public import TiltedIsing.Impl.Height.HeightLatticeMultiplierRegularity
public import TiltedIsing.Impl.Reference.Geometric
public import TiltedIsing.Impl.RG.FiniteWindowTwoRunSelectedMarkedExpansions
public import TiltedIsing.Impl.RG.SelectedPairOnBand
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightShellMoments
import Mathlib.Tactic

@[expose] public section
open Filter MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Transfer
open scoped NNReal ContDiff SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
local notation "E" => ReferenceSamplingPlane
local notation "Z" => ℤ × ℤ

/-- A single ordered colour, with the polarization factor already in the row. -/
theorem pairGroup_bounds_of_mass {X : Type} [MeasurableSpace X] [AddZeroClass X]
    (G : Packet9ScalarGroups 1 X) (c : Fin 2 → Fin 3)
    {a s B : ℝ} (ha : 0 < a) (hs : 0 < s) (hB : 0 ≤ B)
    (hm : G.mass a s ≤ ENNReal.ofReal B) :
    let K := 4 * max 1 (2 / a ^ 2) * B
    let U := fun p => ∑ n, pairRowFourier G c n p
    ‖U 0‖ ≤ K ∧ ∀ p : E, ‖U p - U 0‖ ≤ K * min 1 (‖p‖ / s) := by
  classical
  let W (n : Fin G.count) (d : Fin 2 → Fin 3) :=
    ∫ u, packet9ScalarMarkedRowWeight G a s n d u ∂(G.row n d).base
  have hw (n d) : 0 ≤ W n d := integral_nonneg fun u => by
    unfold packet9ScalarMarkedRowWeight
    positivity
  have hsum : ∑ n, W n c ≤ B :=
    (Finset.sum_le_sum fun n _ =>
      Finset.single_le_sum (f := W n) (fun d _ => hw n d) (Finset.mem_univ c)).trans
      (packet9ScalarGroups_weightedMass_le G a s B hB hm)
  let A := 4 * max 1 (2 / a ^ 2)
  have hA : 0 ≤ A := by unfold A; positivity
  have h4 : 4 ≤ A := by
    unfold A
    linarith [le_max_left (1 : ℝ) (2 / a ^ 2)]
  have h2 : 2 * (2 / a ^ 2) ≤ A := by
    unfold A
    linarith [le_max_left (1 : ℝ) (2 / a ^ 2), le_max_right (1 : ℝ) (2 / a ^ 2)]
  have hp : Measurable (fun u : Fin 1 → X => G.position (u 0)) :=
    G.position_measurable.comp (measurable_pi_apply 0)
  have row (n : Fin G.count) (p : E) :
      ‖pairRowFourier G c n 0‖ ≤ A * W n c ∧
      ‖pairRowFourier G c n p - pairRowFourier G c n 0‖ ≤
        A * W n c * min 1 (‖p‖ / s) := by
    let R := G.row n c
    obtain ⟨hi, hmi, hm0, hm1⟩ := moments_of_connectingWeight R.base _ hp R.density
      R.measurable_density.aestronglyMeasurable ha hs
      (packet9ScalarMarkedRowWeight_integrable G a s B n c hm)
    have h := packet8AnchoredFourier_bounds R.base _ hp R.density hi hmi p
    unfold pairRowFourier
    rw [← mul_sub, norm_mul, norm_mul, Complex.norm_ofNat]
    constructor
    · exact (mul_le_mul_of_nonneg_left (h.1.trans hm0) (by norm_num : (0 : ℝ) ≤ 2)).trans
        (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ A) (hw n c))
    rw [mul_min_of_nonneg _ _ (mul_nonneg hA (hw n c)), mul_one]
    apply le_min
    · calc
        _ ≤ 2 * (2 * W n c) := by
          exact mul_le_mul_of_nonneg_left (h.2.1.trans
            (mul_le_mul_of_nonneg_left hm0 (by norm_num))) (by norm_num)
        _ = 4 * W n c := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 (hw n c)
    · calc
        _ ≤ 2 * (‖p‖ * (2 / a ^ 2 / s * W n c)) :=
          mul_le_mul_of_nonneg_left (h.2.2.trans
            (mul_le_mul_of_nonneg_left hm1 (norm_nonneg _))) (by norm_num)
        _ = 2 * (2 / a ^ 2) * W n c * (‖p‖ / s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2 (hw n c)) (by positivity)
  have total : ∑ n, A * W n c ≤ A * B := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum hA
  constructor
  · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => (row n 0).1).trans total)
  intro p
  dsimp only
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => (row n p).2).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right total (by positivity)

/-- The plane shell multiplier condition determines the reflected multiplier on the ball, including its centre. -/
theorem plane_eqOn_of_two_readouts {D : AdaptedInfraredCutoffData} {g r : ℝ}
    {c : Fin 3 → Bool → ℂ} {U V : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ}
    (hr : 0 < r) (hu : Packet8PlaneShellMultiplier D g (packet8NativeBall r) c U)
    (hv : Packet8PlaneShellMultiplier D g (packet8NativeBall r) c V) (j : ℕ) (i t : Fin 3) :
    Set.EqOn (U j i t ∘ packet8Refl) (V j i t ∘ packet8Refl) (Metric.ball 0 r) := by
  apply continuous_eq_on_ball_of_tested_eq_off_zero hr
    ((hu.1 j i t).comp continuous_packet8Refl) ((hv.1 j i t).comp continuous_packet8Refl)
  intro ψ hs hc hsub
  obtain ⟨J, K, ht⟩ := exists_packet8WardTestProfiles hs hc hsub
  have h := (hu.2 j i t _ J K ht).symm.trans (hv.2 j i t _ J K ht)
  rw [packet8PlanePairing_reflInv, packet8PlanePairing_reflInv] at h
  have hn : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simpa only [Complex.real_smul, Function.comp_apply] using
    mul_left_cancel₀ (inv_ne_zero hn) h

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- Keep the budget and the two Fourier sums on the very same rows. -/
def Packet8BandGroups (T : Packet8NativeTrajectoryAt hb hx w d)
    (r g : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∃ (a : ℝ) (B : ℝ≥0) (L : ℕ → Packet9ScalarGroups 1 Z)
    (V : ℕ → Packet9ScalarGroups 1 E)
    (U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (localPart : ℕ → Fin 3 → Fin 3 → E → ℂ),
    0 < a ∧ 0 < r ∧ (∀ j i t, Summable fun z : Z => ‖T.shellPair j ![(z,i),(0,t)]‖) ∧
    heightPairRowSums T r g c U L V localPart ∧
    ∀ j, let s := infraredScale T.native.shell j
         (L j).position = packet9ScalarLatticePosition ∧ (V j).position = id ∧
         (∀ n col, ((L j).row n col).base = Measure.count) ∧
         (L j).mass a s + (V j).mass a s ≤
           ENNReal.ofReal ((B : ℝ) * (2 : ℝ) ^ (-(j : ℝ) / 128))

/-- Apply the band-group estimate to any plane shell multiplier readout of the same run, coupling and transport. -/
theorem packet8TwoDensityShell_of_bandGroups
    {T : Packet8NativeTrajectoryAt hb hx w d} {r g : ℝ} {c : Fin 3 → Bool → ℂ}
    {Dpl : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ}
    (h : Packet8BandGroups T r g c)
    (hpl : Packet8PlaneShellMultiplier T.native g (packet8NativeBall r) c Dpl) :
    Packet8TwoDensityShell T r Dpl := by
  obtain ⟨a, B, L, V, U, Q, ha, hr, _, ⟨hu, hrows⟩, hm⟩ := h
  let A := 4 * max 1 (2 / a ^ 2)
  refine ⟨2 * A * B, 1 / 128, by unfold A; positivity, by norm_num, ?_⟩
  intro i t j
  let s := infraredScale T.native.shell j
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  let b := (B : ℝ) * (2 : ℝ) ^ (-(j : ℝ) / 128)
  have hb0 : 0 ≤ b := by unfold b; positivity
  have budget : (L j).mass a s + (V j).mass a s ≤ ENNReal.ofReal b := (hm j).2.2.2
  have hL := pairGroup_bounds_of_mass (L j) ![i,t] ha hs hb0
    ((le_add_of_nonneg_right bot_le).trans budget)
  have hV := pairGroup_bounds_of_mass (V j) ![i,t] ha hs hb0
    ((le_add_of_nonneg_left bot_le).trans budget)
  let l := fun p => ∑ n, pairRowFourier (L j) ![i,t] n p
  let v := fun p => ∑ n, pairRowFourier (V j) ![i,t] n p
  intro R
  have eq (p : E) (hp : p ∈ Metric.ball 0 r) :
      R p = l p - v (packet8ModeMomentum p) := by
    obtain ⟨hl, hv⟩ := hrows j i t p hp
    have he : WithLp.toLp 2 ![(packet8Refl p).1, (packet8Refl p).2] =
        packet8ModeMomentum p := by
      ext k
      fin_cases k
      · exact (packet8ModeMomentum_coord p).1.symm
      · exact (packet8ModeMomentum_coord p).2.symm
    rw [he] at hv
    have hl' := (hasSum_fintype _).unique hl
    have hv' := (hasSum_fintype _).unique hv
    have hu' : U j i t (packet8Refl p) = Dpl j i t (packet8Refl p) :=
      plane_eqOn_of_two_readouts hr hu hpl j i t hp
    dsimp only [l, v, R]
    rw [hl', hv', hu', sub_sub_sub_cancel_right]
  have hzero := eq 0 (Metric.mem_ball_self hr)
  rw [map_zero] at hzero
  have coeff : 2 * A * (B : ℝ) * ((2 : ℝ) ^ (-(1 / 128 : ℝ))) ^ j = A * b + A * b := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      show -(1 / 128 : ℝ) * j = -(j : ℝ) / 128 by ring]
    unfold b
    ring
  rw [coeff, hzero]
  constructor
  · exact (norm_sub_le _ _).trans (add_le_add hL.1 hV.1)
  intro p hp
  rw [eq p hp, sub_sub_sub_comm, add_mul]
  have hv := hV.2 (packet8ModeMomentum p)
  rw [packet8ModeMomentum.norm_map] at hv
  exact (norm_sub_le _ _).trans (add_le_add (hL.2 p) hv)

/-- The row mass also supplies continuity on the entire momentum plane. -/
theorem continuous_pairRowFourier_of_mass {X : Type} [MeasurableSpace X] [AddZeroClass X]
    (G : Packet9ScalarGroups 1 X) (c : Fin 2 → Fin 3) (n : Fin G.count)
    {a s B : ℝ} (ha : 0 < a) (hs : 0 < s) (hm : G.mass a s ≤ ENNReal.ofReal B) :
    Continuous (pairRowFourier G c n) := by
  let R := G.row n c
  have hp : Measurable (fun u : Fin 1 → X => G.position (u 0)) :=
    G.position_measurable.comp (measurable_pi_apply 0)
  have hi := (moments_of_connectingWeight R.base _ hp R.density
    R.measurable_density.aestronglyMeasurable ha hs
    (packet9ScalarMarkedRowWeight_integrable G a s B n c hm)).1
  unfold pairRowFourier packet8AnchoredFourier
  refine continuous_const.mul (continuous_of_dominated
    (bound := fun u => ‖R.density u‖) ?_ ?_ hi.norm ?_)
  · intro p
    have hc : Continuous (packet8ForwardPhase p) := by unfold packet8ForwardPhase; fun_prop
    exact ((hc.measurable.comp hp).mul R.measurable_density).aestronglyMeasurable
  · intro p
    exact Eventually.of_forall fun u => by rw [norm_mul, norm_phase, one_mul]
  · refine Eventually.of_forall fun u => ?_
    unfold packet8ForwardPhase
    fun_prop

/-- The tested route only needs the joint budget and sampling on those witnesses. -/
theorem packet8BandGroups_of_testedResiduals
    {SP : Packet10SectorLawStoppedProducerInputs F}
    {A : Packet10SectorLawTraceAt SP hb hx} {m C ρ σ : ℝ}
    (M : Packet8TracedCovarianceMember A m C ρ σ) {r a : ℝ} (B : ℝ≥0)
    (hr : 0 < r) (ha : 0 < a) (hlat : A.trajectory.ShellPointwise)
    (U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ)
    (hpl : Packet8PlaneShellMultiplier A.trajectory.native M.coupling
      (packet8NativeBall r) (packet9ChiralityTransport A.trajectory.native M.density.c) U)
    (L : ℕ → Packet9ScalarGroups 1 Z) (V : ℕ → Packet9ScalarGroups 1 E)
    (hm : ∀ j, let s := infraredScale A.trajectory.native.shell j
               (L j).position = packet9ScalarLatticePosition ∧ (V j).position = id ∧
               (∀ n col, ((L j).row n col).base = Measure.count) ∧
               (L j).mass a s + (V j).mass a s ≤
                 ENNReal.ofReal ((B : ℝ) * (2 : ℝ) ^ (-(j : ℝ) / 128)))
    (htest : ∀ j i t (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball (0 : E) r \ ({0} : Set E) →
      ∫ p, ψ p • selectedLatticeResidual A.trajectory (L j) j i t p =
        ∫ p, ψ p • selectedPlaneResidual U (V j) j i t p) :
    Packet8BandGroups A.trajectory r M.coupling
      (packet9ChiralityTransport A.trajectory.native M.density.c) := by
  have hs (j) : 0 < infraredScale A.trajectory.native.shell j :=
    div_pos A.trajectory.native.shell.dStar.property (by positivity)
  have hcL (j i t) : Continuous (selectedLatticeResidual A.trajectory (L j) j i t) := by
    unfold selectedLatticeResidual
    exact (continuous_latticeMultiplier (hlat.summable j i t)).sub
      (continuous_finsetSum _ fun n _ => continuous_pairRowFourier_of_mass
        (L j) ![i,t] n ha (hs j) ((le_add_of_nonneg_right bot_le).trans (hm j).2.2.2))
  have hcV (j i t) : Continuous (selectedPlaneResidual U (V j) j i t) := by
    have hk : Continuous (fun p : E =>
        WithLp.toLp 2 ![(packet8Refl p).1, (packet8Refl p).2]) := by
      change Continuous (fun p : E => packet8Coords.symm (packet8Refl p))
      exact packet8Coords.symm.continuous.comp continuous_packet8Refl
    unfold selectedPlaneResidual
    exact ((hpl.1 j i t).comp continuous_packet8Refl).sub
      (continuous_finsetSum _ fun n _ => (continuous_pairRowFourier_of_mass
        (V j) ![i,t] n ha (hs j) ((le_add_of_nonneg_left bot_le).trans (hm j).2.2.2)).comp hk)
  obtain ⟨Q, hQ⟩ := selectedPairOnBand_of_stoppedCoupling_and_testedResidualEquality
    M r U L V hr hpl hcL hcV htest
  exact ⟨a, B, L, V, U, Q, ha, hr, hlat.summable, hQ, hm⟩

/-- Producer to supply on the selected density, before choosing a plane witness. -/
def Packet8AtomicBandRows {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) (C r : ℝ) : Prop :=
  Packet8AtomicEventually P fun A J =>
    ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched
      (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5 P).radius_pos J.field_pos) C),
    Packet8BandGroups A.trajectory r (J.inverse A.trajectory.quarticLimit)
      (packet9ChiralityTransport A.trajectory.native (Classical.choice hd).c)

/-- The corrected atomic conclusion at exactly the original choices. -/
def Packet8AtomicP4 {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) (C r : ℝ) : Prop :=
  ∀ᶠ β₀ : ℝ in atTop, ∀ hbase : (packet8_stoppedReference_of_packet5 P).base ≤ β₀,
    ∀ (densityAt : Packet8AtomicOn P β₀ hbase fun A J =>
      Nonempty (Packet8NativeSelectedDensityAt A.matched
        (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
          (packet8_stoppedReference_of_packet5 P).radius_pos J.field_pos) C))
      (planeAt : Packet8AtomicOn P β₀ hbase fun A J =>
        ∃ μ f, Packet8AtomicAnchored A.trajectory.native (J.inverse A.trajectory.quarticLimit) r μ f),
      ∀ β hβ hb x y hx,
        let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance F hF
          P.toPacket10SectorLawStoppedProducerInputs β₀ hβ hb hx
        let density := Classical.choice (densityAt β hβ hb x y hx)
        let shell := planeAt β hβ hb x y hx
        Packet8TwoDensityShell A.trajectory r
          (packet8AtomicPlaneRows A.trajectory.native density.c
            shell.choose shell.choose_spec.choose)

/-- Contract the exact labelled limits, then use band uniqueness. -/
theorem packet8AtomicP4_of_bandRows {hF : Admissible F}
    {P : Packet10SectorLawStoppedProducerInputsForP8 F hF} {C r : ℝ}
    (hS : Packet8AtomicShell P r) (hG : Packet8AtomicBandRows P C r) :
    Packet8AtomicP4 P C r := by
  filter_upwards [hS, hG] with β₀ hS₀ hG₀
  intro hbase densityAt planeAt β hβ hβr x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance F hF
    P.toPacket10SectorLawStoppedProducerInputs β₀ hβ hβr hx
  let J := (packet8_stoppedReference_of_packet5 P).referenceAt β₀ hbase β hβ hβr x y hx
  let D := A.trajectory.native
  let g := J.inverse A.trajectory.quarticLimit
  let sh := planeAt β hβ hβr x y hx
  let μ := sh.choose
  let f := sh.choose_spec.choose
  obtain ⟨hσ, hf, hlim⟩ := sh.choose_spec.choose_spec
  let : ∀ j a b, SigmaFinite (μ j a b) := hσ
  have hDl := packet8PlaneShellMultiplierLabelled_of_anchored μ f hf
    (D := D) (g := g) (U := packet8NativeBall r) (fun j a b ψ J₁ J₂ ht => by
      rw [packet9PlaneShell_eq_limUnder_fourSource]
      exact (hlim j a b ψ J₁ J₂ ht).limUnder_eq)
  apply packet8TwoDensityShell_of_bandGroups
    (hG₀ hbase β hβ hβr x y hx (densityAt β hβ hβr x y hx))
  refine packet8PlaneShellMultiplier_of_labelledShellLimits
    (hS₀ hbase β hβ hβr x y hx) _ hDl ?_
  rintro j a b J₁ J₂ ⟨ψ, ht⟩
  rw [packet9PlaneShell_eq_limUnder_fourSource, (hlim j a b ψ J₁ J₂ ht).limUnder_eq]
  exact hlim j a b ψ J₁ J₂ ht

open TiltedIsing.Impl.Reference.Packet7R1

/-- The two occurrence expansions and the weighted sum over the mark scale suffice. -/
theorem packet8BandGroups_of_markedExpansions
    {T : Packet8NativeTrajectoryAt hb hx w d} {r g a : ℝ} {c : Fin 3 → Bool → ℂ}
    {L : ℕ → Packet9ScalarGroups 1 Z} {V : ℕ → Packet9ScalarGroups 1 E}
    {U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ} {Q : ℕ → Fin 3 → Fin 3 → E → ℂ}
    (hr : 0 < r) (ha : 0 < a) (hlat : T.ShellPointwise)
    (hL : selectedLatticeMarkedExpansion T r L Q)
    (hV : selectedPlaneMarkedExpansion T g r c U V Q)
    (K : ℝ≥0)
    (hmark : ∀ j, let s := infraredScale T.native.shell j
                  (L j).mass a s + (V j).mass a s ≤ ENNReal.ofReal ((K : ℝ) *
                    (decay (1/4)^j + ∑ l ∈ Finset.range (j+1),
                      decay (1/4)^(j-l) * decay (1/32)^l))) :
    Packet8BandGroups T r g c := by
  obtain ⟨hsum, hpos, hbase, hid⟩ :=
    selectedPairRowSums_of_markedExpansions T g r c U L V Q hL hV
  have hq := decay_pos (1 / 32)
  have ht := decay_pos (1 / 4)
  have hlt : decay (1 / 4) < decay (1 / 32) := by
    rw [← div_lt_one hq, decay_div]
    exact decay_lt_one (by norm_num)
  let D := 1 - decay (1 / 4) / decay (1 / 32)
  have hD : 0 < D := sub_pos.mpr ((div_lt_one hq).mpr hlt)
  have hcoef : 0 ≤ 1 + 1 / D := by positivity
  let B : ℝ≥0 := ⟨K * (1 + 1 / D), mul_nonneg K.property hcoef⟩
  refine ⟨a, B, L, V, U, Q, ha, hr, hlat.summable, hsum,
    fun j => ⟨hpos j, hid j, hbase j, ?_⟩⟩
  refine (hmark j).trans (ENNReal.ofReal_le_ofReal ?_)
  have hweak : decay (1/32)^j ≤ (2 : ℝ) ^ (-(j : ℝ) / 128) := by
    rw [decay_pow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) j]
  calc
    _ ≤ (K : ℝ) * (decay (1/32)^j + decay (1/32)^j / D) :=
      mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ ht.le hlt.le j)
        (geometric_convolution_le hq ht.le hlt j)) K.property
    _ = (B : ℝ) * decay (1/32)^j := by
      change _ = (K : ℝ) * (1 + 1 / D) * _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hweak B.property

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
end
