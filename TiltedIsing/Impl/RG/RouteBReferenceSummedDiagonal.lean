-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRestoredDiagonalOrders
public import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeSeries
import TiltedIsing.Impl.RG.RouteBReferenceDiagonalZeroFibre

/-! # Route B diagonal reduction after summing the positive orders -/

public section

open Filter PowerSeries
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Weak51.FiniteWindow.TwoRun

/-- A vanishing joint difference of tested native words transports the
positive-order probe limit. The moving words may have a different
period-dependent representation of each actual marked order. -/
theorem routeB_nativePositiveProbeSum_tendsto_of_absolute_word_difference
    {ι : Type*} {l : Filter ι} {I : ℕ → Type*}
    (moving fixed : (L : ι) → (n : ℕ) → I n → ℂ)
    (order : ι → ℕ → ℂ) (envelope : ι → ℝ≥0∞) (target : ℂ)
    (hFixed : ∀ᶠ L in l, Summable (fun n => ∑' a : I n, fixed L n a))
    (hActual : ∀ᶠ L in l, ∀ n, HasSum (moving L n) (order L n))
    (hBound : ∀ᶠ L in l, (∑' a : Σ n, I n, ‖moving L a.1 a.2 - fixed L a.1 a.2‖ₑ) ≤ envelope L)
    (hZero : Tendsto envelope l (𝓝 0))
    (hLimit : Tendsto (fun L => ∑' n, ∑' a : I n, fixed L n a) l (𝓝 target)) :
    Tendsto (fun L => ∑' n, order L n) l (𝓝 target) := by
  let Δ (L : ι) (a : Σ n, I n) := moving L a.1 a.2 - fixed L a.1 a.2
  have hDiff : Tendsto (fun L => ∑' a, Δ L a) l (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZero
      (Eventually.of_forall fun _ => bot_le) ?_
    exact hBound.mono fun L hL => enorm_tsum_le_tsum_enorm.trans hL
  have hTotal := hDiff.add hLimit
  rw [zero_add] at hTotal
  refine hTotal.congr' ?_
  filter_upwards [hFixed, hActual, hBound, hZero.eventually (gt_mem_nhds ENNReal.zero_lt_top)]
    with L hFL hAL hBL hEL
  have hDL : Summable (Δ L) := Summable.of_enorm (hBL.trans_lt hEL).ne
  have hInner (n : ℕ) : Summable (fun a : I n => Δ L ⟨n,a⟩) :=
    hDL.sigma_factor n
  have hOrders : Summable (fun n => ∑' a : I n, Δ L ⟨n,a⟩) := hDL.sigma
  rw [hDL.tsum_sigma, ← hOrders.tsum_add hFL]
  apply tsum_congr
  intro n
  have heq (a : I n) : moving L n a - Δ L ⟨n,a⟩ = fixed L n a := by
    dsimp only [Δ]
    abel
  have hFixedOrder : Summable (fixed L n) :=
    ((hAL n).summable.sub (hInner n)).congr heq
  rw [← (hInner n).tsum_add hFixedOrder]
  exact (tsum_congr (fun a => sub_add_cancel (moving L n a) (fixed L n a))).trans (hAL n).tsum_eq

/-- In the lattice diagonal's field units, the finite-period direct
carry tends to the incoming native density times the edge amplitude. -/
theorem routeB_nativeCarry_scaled_tendsto_of_finiteDensity
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (w : ℤˣ) (a : ℂ)
    (hdiv : nativeDivisor D g (j+1) ≠ 0)
    (hDensity : Tendsto (fun L => nativeFiniteDensity D g w L j) atTop
      (𝓝 (packet7C3ComplexDensity D g j w))) :
    let P := packet7C3Parameters D
    let R := packet7InitialRadius D
    let S := gmt20NativeSourcePotential P packet7C3UVProfile R packet7Gaussian g w w
    let ζ := a * nativeDivisor D g (j+1) / packet7C3ComplexOutgoingDensity D g 0 w
    Tendsto (fun L => ζ * (nativeCarry D j g * nativeOutgoingProbe D g w L j (S j L)))
      atTop (𝓝 (a * packet7C3ComplexDensity D g j w)) := by
  intro P R S ζ
  refine (hDensity.const_mul a).congr fun L => ?_
  simp only [nativeFiniteDensity, nativeCalibratedInsertion, map_smul, smul_eq_mul,
    ζ, nativeCarry, div_eq_mul_inv, S, R, P]
  calc
    _ = (a * (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹) *
        (nativeDivisor D g (j+1) * (nativeDivisor D g (j+1))⁻¹) *
        nativeOutgoingProbe D g w L j (S j L) := by rw [mul_inv_cancel₀ hdiv, mul_one]; ring
    _ = _ := by dsimp only [P, R, S]; ring

/-- The direct carry of the actual lattice root agrees with the native
period limit at each depth. At zero the incoming value is the 
carry of the compact UV seed. -/
theorem routeBRestoredInitialOrdinaryQuartic_sourceCarry_tendsto_of_initialCarry
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) (e : CoefficientRgEdge) (i : Fin 2) :
    let D := physicalNativeShellChart A
    let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let q₀ := packet7C3ComplexOutgoingDensity D g 0 w
    let R := packet7InitialRadius D
    let P := packet7C3Parameters D
    let S := gmt20NativeSourcePotential P packet7C3UVProfile R packet7Gaussian g w w
    let ζ := c e.2 i * nativeDivisor D g (j+1) / q₀
    q₀ ≠ 0 → nativeDivisor D g (j+1) ≠ 0 →
    X.toPrimitive.sourceCarry 0 e i i = c e.2 i →
    Tendsto (fun L => nativeFiniteDensity D g w L j) atTop
      (𝓝 (packet7C3ComplexDensity D g j w)) →
    Tendsto (fun L => ζ * (nativeCarry D j g * nativeOutgoingProbe D g w L j (S j L)))
      atTop (𝓝 (X.toPrimitive.sourceCarry j e i i)) := by
  intro D X w q₀ R P S ζ hq hdiv hZero hDensity
  have h := routeB_nativeCarry_scaled_tendsto_of_finiteDensity D g j w (c e.2 i) hdiv hDensity
  have hTarget : X.toPrimitive.sourceCarry j e i i =
      c e.2 i * packet7C3ComplexDensity D g j w := by
    cases j with
    | zero =>
      rw [hZero, show packet7C3ComplexDensity D g 0 w = 1 from div_self hq, mul_one]
    | succ j =>
      rw [Item5PrimitivePrefix.sourceCarry, ite_eq_right (Nat.succ_ne_zero j)]
      change (if i = i then c e.2 i * (packet7C3Density D g (j+1) w : ℂ) else 0) = _
      rw [ite_eq_left rfl, packet7C3ComplexDensity_real]
  rw [hTarget]
  exact h

/-- Once the direct carry is matched, the zeroth lattice order requires
only the signed unary self-contraction limit. -/
theorem routeBRestoredInitialOrdinaryQuartic_zeroOrder_tendsto_of_self_limit
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) (e : CoefficientRgEdge) (i : Fin 2) :
    let D := physicalNativeShellChart A
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let q₀ := packet7C3ComplexOutgoingDensity D g 0 w
    let R := packet7InitialRadius D
    let P := packet7C3Parameters D
    let S := gmt20NativeSourcePotential P packet7C3UVProfile R packet7Gaussian g w w
    let ζ := c e.2 i * nativeDivisor D g (j+1) / q₀
    let a : Fin 2 → JetLeg := fun l => (![jetBlackLabel i, jetWhiteLabel i] l, JetMultiIndex.zero)
    let row (u : (Fin 2 → Pt) × OrderedFieldRoot) :=
      orderedFieldRoot (X.paired j) (X.sourcePrepared j) [e] u.2 2 a
        (fun l => u.1 l + anchor e)
    q₀ ≠ 0 → nativeDivisor D g (j+1) ≠ 0 →
    X.sourceCarry 0 e i i = c e.2 i →
    Tendsto (fun L => nativeFiniteDensity D g w L j) atTop
      (𝓝 (packet7C3ComplexDensity D g j w)) →
    Summable (fun u => ‖row u‖) →
    Tendsto (fun L => ζ * nativeOutgoingProbe D g w L (j+1)
        (nativeSelfContraction D g L j (S j L))) atTop
      (𝓝 (∑' u : (Fin 2 → Pt) × JetKernelOneStepCanonicalSelfIndex,
        sourceRGRawColorContraction (X.paired j) 1 u.2.datum (fun _ => X.sourcePrepared j [e])
          2 a (fun l => u.1 l + anchor e))) →
    Tendsto (fun L => ζ * (nativeCarry D j g * nativeOutgoingProbe D g w L j (S j L) +
      nativeOutgoingProbe D g w L (j+1) (nativeSelfContraction D g L j (S j L)))) atTop
      (𝓝 (X.diagonalOrdinaryOrder j e i 0)) := by
  intro D X w q₀ R P S ζ a row hq hdiv hZero hDensity hMass hSelf
  have hC := routeBRestoredInitialOrdinaryQuartic_sourceCarry_tendsto_of_initialCarry
    A b g c V hfin j e i hq hdiv hZero hDensity
  have h := X.diagonalOrdinaryOrder_zero_eq_carry_add_self_of_summable j e i hMass
  dsimp only at h
  rw [← item5_bilinearSymbol_zero, ← X.sourceCarry_eq_input_read j rfl] at h
  rw [h]
  simpa only [mul_add] using hC.add hSelf

/-- The lattice diagonal follows from the signed zero-order limit and the
limit of the summed positive orders. Both limits use the same native
probe and incoming marked potential. -/
theorem routeBRestoredInitialOrdinaryQuartic_diagonal_of_summed_probe_limits
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) (e : CoefficientRgEdge) (i : Fin 2) :
    let D := physicalNativeShellChart A
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let q₀ := packet7C3ComplexOutgoingDensity D g 0 w
    let R := packet7InitialRadius D
    let P := packet7C3Parameters D
    let S := gmt20NativeSourcePotential P packet7C3UVProfile R packet7Gaussian g w w
    let U := gmt20NativePotential P packet7C3UVProfile R packet7Gaussian g
    let C (L : ℝ) := nativeReceivingCovariance D g L j
    let B (L : ℝ) := substitute (gmt20NativeShellInput P R L (nativeStepRatio D g j) (U j L))
    let J (L : ℝ) := substitute (rescaleEven (nativeDivisor D g j)⁻¹ (S j L))
    let read (L : ℝ) := nativeOutgoingProbe D g w L (j+1)
    let ζ : ℂ := c e.2 i * nativeDivisor D g (j+1) / q₀
    Tendsto (fun L => nativeFiniteDensity D g w L (j+1)) atTop
      (𝓝 (packet7C3ComplexDensity D g (j+1) w)) →
    (∀ᶠ L : ℝ in atTop,
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight P packet7C3UVProfile
        R packet7Gaussian g L N) ≠ 0) ∧
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
      Summable (fun n => ‖scalarPart (stepLogCoefficient (C L) (B L) n)‖)) →
    Tendsto (fun L => ζ * (nativeCarry D j g * nativeOutgoingProbe D g w L j (S j L) +
      read L (nativeSelfContraction D g L j (S j L)))) atTop
      (𝓝 (X.diagonalOrdinaryOrder j e i 0)) →
    Tendsto (fun L => ζ * (∑' n : ℕ, read L (coeff (n+1)
      (markedStepLogSeries (partialWick (C L)) (B L) (J L))))) atTop
      (𝓝 (∑' n : ℕ, X.diagonalOrdinaryOrder j e i (n+1))) →
    HasSum (X.diagonalOrdinaryOrder j e i) (X.bilinearRead j e i i) →
    X.bilinearRead j e i i =
      c e.2 i * (nativeDivisor D g (j+1) * packet7C3Density D g (j+1) w) := by
  intro D X w q₀ R P S U C B J read ζ hDensity hGuards hZero hPositive hX
  have hSum := hX.summable.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, hX.tsum_eq] at hSum
  have hLattice := hZero.add hPositive
  rw [hSum] at hLattice
  let scale := c e.2 i * nativeDivisor D g (j+1)
  have hNative := hDensity.const_mul scale
  have hSame : ∀ᶠ L in atTop, scale * nativeFiniteDensity D g w L (j+1) =
      ζ * (nativeCarry D j g * nativeOutgoingProbe D g w L j (S j L) +
        read L (nativeSelfContraction D g L j (S j L))) +
      ζ * (∑' n : ℕ, read L (coeff (n+1)
        (markedStepLogSeries (partialWick (C L)) (B L) (J L)))) := by
    filter_upwards [hGuards] with L hL
    obtain ⟨hUV, hIR, hVac⟩ := hL
    have hRead := routeB_nativeFiniteDensity_eq_zero_add_positive_of_vacuumLog D g w L j hUV hIR hVac
    change nativeFiniteDensity D g w L (j+1) = q₀⁻¹ * _ at hRead
    change scale * nativeFiniteDensity D g w L (j+1) = _
    rw [hRead, ← mul_add]
    unfold ζ scale
    ring
  simpa only [scale, packet7C3ComplexDensity_real, mul_assoc] using
    tendsto_nhds_unique hLattice (hNative.congr' hSame)

end TiltedIsing.Impl.RG.Packet3
