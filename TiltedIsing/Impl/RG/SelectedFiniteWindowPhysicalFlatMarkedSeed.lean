-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowFlatSeedAllCoordinates
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferUVJointMass

/-! # Signed receiving read of the physical flat marked seed -/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The actual finite-cutoff flat source probe has the signed receiving
sum of the priced bare marked words. The same table serves all ordered
transfer tests chosen on the flat part of the profile. -/
theorem finiteWindowTransferUV_flatMarkedVertex_hasSum_of_setwise
    (w : Window) (g : ℝ) {m : ℕ} (hm : 0 < m)
    (q : Fin m → ℤ × ℤ) (B : 𝓢(ReferenceSamplingPlane, ℂ)) (a : Fin m → Bool → ℂ)
    (hB : ∀ i, packet8ProfileFourier B (packet8UVTransfer w.D w.L (q i)) = 1)
    {R : ℝ≥0} (hR : 0 < R) (hg : ‖(g : ℂ)‖ < R)
    (hN : packet7InitialRadius w.D ≤ gmt20NativeUVRadius w.M)
    (hVac : ∀ u ∈ closedBall (0 : ℂ) R,
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters w.D) packet7C3UVProfile
        (packet7InitialRadius w.D) packet7Gaussian u w.L w.M) ≠ 0)
    (k : ℤ) (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (top : NativeUVC3TopDilation) (N : ℕ) (hCut : (w.M : ℤ) = (N : ℤ)+k+1)
    (hTop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L ((N : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2)*w.L) top N n)
    (hTopN : 1 ≤ N) (hSide : 1 ≤ packet7InitialRadius w.D / 2 * w.L)
    (V : ∀ f : {f : ℕ // Even f ∧ 0 < f}, (Fin f.val → Bool × Bool) → VM f.val m) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let s := c/2
    let T := s*w.L
    let hs := packet7InitialRadius_half_pos w.D
    let hT := mul_pos hs w.pos
    let : Fact (0 < T) := ⟨hT⟩
    let K (i : Fin m) (χ : Bool) := a i χ • ((w.L : ℂ) • B)
    let b (i : Fin m) (χ : ℤˣ) := a i (decide (χ = 1))
    let row (f : {f : ℕ // Even f ∧ 0 < f}) (β : Fin f.val → Bool × Bool) (i : ℕ × (Fin m → ℤˣ)) :=
      finiteWindowMarkedUVRow w g top N f.property.2 b β i.1 i.2
    let A (i : Fin m) (e : PilotEntry w) := if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0
    let Q := nativeReceivingLowModeProjection c w.L 0
    let X (t : Fin m → ℂ) := gmt20NativeShellInput P c w.L (zAt w g 0)
      (logNormalized (packet9PilotAmplitudeHistory w g K (fun i e => t i * A i e) 0))
    (∀ f β, (∑' i, (row f β i).variation univ) ≠ ⊤) →
    (∀ f β F, MeasurableSet F → HasSum (fun i => row f β i F) (V f β F)) →
    ∀ u, HasSum (fun p : SelectedScalarInputWord => (basis _).coord u
      (Q (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
        q (finiteWindowBareMarkedVertex V p))))
        (gmt20MixedDerivative (fun t => (basis _).coord u (Q (X t)))) := by
  intro P c s T hs hT _ K b row A Q X hMass hV
  have hgR : (g : ℂ) ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall, dist_zero_right]
    exact hg.le
  have hVac0 : scalarPart (packet9PilotAmplitudeHistory w g K 0 0) ≠ 0 := by
    simpa only [packet9PilotAmplitudeHistory, packet9PilotUVModeWeight, Pi.zero_apply, zero_mul,
      zero_smul, Finset.sum_const_zero, add_zero, gmt20NativeUVWeight, Int.cast_natCast]
      using hVac (g : ℂ) hgR
  apply finiteWindowBareMarkedVertex_hasSum_of_evenCoordinates w g q K A V hVac0
  intro u hu he hM
  let f : {f : ℕ // Even f ∧ 0 < f} := ⟨u.card,he,Finset.card_pos.mpr hu⟩
  let : Fact (0 < T) := ⟨hT⟩
  obtain ⟨_,_,_,_,_,_,HV⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv := (HV T hT hSide).continuous
  have hFin (β : Fin u.card → Bool × Bool) (r : ℕ) (ω : Fin m → ℤˣ) :
      IsFiniteMeasure (nativeUVC3TopCoefficient T s hT hs top 0 N r (fun i => decide (ω i = 1))
        β (.inl ⟨0,Finset.card_pos.mpr hu⟩)).variation := by
    let : Nonempty (Fin (r+m)) := ⟨⟨0,by omega⟩⟩
    exact topCoefficient_finiteVariation T hT s hs hv top 0 N _ β _

  exact finiteWindowTransferUV_flatMarkedCoord_of_setwise w g hm q B a hB
    hR hg hN hVac k hk top N hCut hTop hTopN hSide hu hM (V f) hFin (hMass f) (hV f)

/-- The joint UV price produces one marked receiving table before
the flat probe or ordered transfers are chosen. Its read is the
physical mixed amplitude jet for those transfers. -/
theorem finiteWindowTransferUV_flatMarkedVertex_of_jointSeed
    (w : Window) (g : ℝ) {m : ℕ} (hm : 0 < m) (a : Fin m → Bool → ℂ)
    {R : ℝ≥0} (hR : 0 < R) (hg : ‖(g : ℂ)‖ < R)
    (hN : packet7InitialRadius w.D ≤ gmt20NativeUVRadius w.M)
    (hVac : ∀ u ∈ closedBall (0 : ℂ) R,
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters w.D) packet7C3UVProfile
        (packet7InitialRadius w.D) packet7Gaussian u w.L w.M) ≠ 0)
    (k : ℤ) (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (top : NativeUVC3TopDilation) (N : ℕ) (hCut : (w.M : ℤ) = (N : ℤ)+k+1)
    (hTop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L ((N : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2)*w.L) top N n)
    (hTopN : 1 ≤ N) (hSide : 1 ≤ packet7InitialRadius w.D / 2 * w.L)
    (κ ρ d : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hd : 1 ≤ d)
    (γ σ C E : ℝ≥0∞) (hσ : σ ≠ 0) (hC : C < ⊤) (hE : E < ⊤)
    (hz : ‖(1 + zAt w g 0)⁻¹‖ ≤ d) :
    let P := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let s := c/2
    let T := s*w.L
    let hs := packet7InitialRadius_half_pos w.D
    let hT := mul_pos hs w.pos
    let : Fact (0 < T) := ⟨hT⟩
    let : Fact (0 < (1 : ℝ)*T) := ⟨by simpa only [one_mul] using hT⟩
    let mass := nativeUVC3TopSteinerInputMass T s hT hs top N 0 κ (ρ*d)
    let b (i : Fin m) (χ : ℤˣ) := a i (decide (χ = 1))
    let F := {f : ℕ // Even f ∧ 0 < f}
    let x := ‖(g : ℂ) / P.discriminant‖ₑ
    x ≤ γ →
    (∀ ω : Fin m → ℤˣ, ‖(m.factorial : ℂ) *
      (∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹) *
      ∏ i, b i (ω i)‖ₑ ≤ C) →
    referenceUV_uvJointMass γ σ mass ≤ E →
    ∃ V : ∀ f : F, (Fin f.val → Bool × Bool) → VM f.val m,
      (∑' f : F, ∑ β, nativeJetMass T κ ρ 1 1 (fun _ => []) (V f β)) ≤
        C * (∑' f : ℕ, ∑' r : ℕ, x^r * mass r m f) ∧
      ∀ (q : Fin m → ℤ × ℤ) (B : 𝓢(ReferenceSamplingPlane, ℂ)),
        (∀ i, packet8ProfileFourier B (packet8UVTransfer w.D w.L (q i)) = 1) →
        let K (i : Fin m) (χ : Bool) := a i χ • ((w.L : ℂ) • B)
        let A (i : Fin m) (e : PilotEntry w) := if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0
        let Q := nativeReceivingLowModeProjection c w.L 0
        let X (t : Fin m → ℂ) := gmt20NativeShellInput P c w.L (zAt w g 0)
          (logNormalized (packet9PilotAmplitudeHistory w g K (fun i e => t i * A i e) 0))
        ∀ u, HasSum (fun p : SelectedScalarInputWord => (basis _).coord u
          (Q (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
            q (finiteWindowBareMarkedVertex V p))))
            (gmt20MixedDerivative (fun t => (basis _).coord u (Q (X t)))) := by
  intro P c s T hs hT ht hrt mass b F x hgγ hCal hJoint
  let : Fact (0 < T) := ht
  let : Fact (0 < (1:ℝ)*T) := hrt
  obtain ⟨V,hV,_,hPrice⟩ :=
    finiteWindowMarkedUV_groupedMass_of_jointSeed w g top N b κ ρ d hκ hρ hd γ σ C E
      hσ hC hE hz hgγ hCal hJoint
  refine ⟨V,hPrice,?_⟩
  have hSum : (∑' f : ℕ, ∑' r : ℕ, x^r * mass r m f) < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right
      ((finitePreparedSeed_evaluatedSlice_le_of_jointDegree hJoint hgγ m).trans_lt hE).ne
      (pow_ne_zero m hσ)
  have hMass (f : F) := finiteWindowMarkedUV_groupedVariation_of_seedMass w g top N
    f.property.1 f.property.2 b κ ρ d hκ hρ hd C hC hz hCal
    ((ENNReal.le_tsum f.val).trans_lt hSum)
  intro q B hB K A Q X u
  exact finiteWindowTransferUV_flatMarkedVertex_hasSum_of_setwise w g hm q B a hB
    hR hg hN hVac k hk top N hCut hTop hTopN hSide V hMass hV u

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
