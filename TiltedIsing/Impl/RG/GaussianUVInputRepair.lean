-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInput
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import Mathlib.Tactic

/-! # Faithful sibling clauses for the Gaussian UV input

This file leaves the statement untouched. It adds measurable limit
witnesses, the higher scalar and vacuum obligations at the objects, and
the exact coupling/source normalization. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open GMT20Parameters

/-! ### D1: measurable witnesses for the quadratic limit -/

/-- The two-step limit clause for `Y`, with the measurability needed for
its weighted `lintegral` limits and the subsequent Fatou argument. -/
def Packet8UVYLimitsMeasuredAt (D : AdaptedInfraredCutoffData)
    (c c' : ℝ) : Prop :=
  0 < c' ∧ c' < c ∧
    ∃ (YL : ℝ → ℤˣ → ℤˣ → ℕ → ℝ × ℝ → ℂ)
      (Yinf : ℤˣ → ℤˣ → ℕ → ℝ × ℝ → ℂ),
      (∀ L ω₁ ω₂ r, AEStronglyMeasurable (YL L ω₁ ω₂ r) volume) ∧
      (∀ ω₁ ω₂ r, AEStronglyMeasurable (Yinf ω₁ ω₂ r) volume) ∧
      (∀ L : ℝ, 8 ≤ packet8UVTorusSize D L → ∀ (ω₁ ω₂ : ℤˣ) (r : ℕ),
        Tendsto (fun N : ℤ => packet8UVPairNorm D c' L
          (fun z => packet8UVYkernel D r L N ω₁ ω₂ z - YL L ω₁ ω₂ r z)) atTop (𝓝 0)) ∧
      ∀ (ω₁ ω₂ : ℤˣ) (r : ℕ) (R : ℝ), 0 < R →
        Tendsto (fun L : ℝ => ∫⁻ z in {z : ℝ × ℝ | GMT20Parameters.planeNorm z ≤ R},
          ‖YL L ω₁ ω₂ r z - Yinf ω₁ ω₂ r z‖ₑ * packet8UVPairWeight D c' z) atTop (𝓝 0)

def Packet8UVYLimitsMeasured (D : AdaptedInfraredCutoffData) (c : ℝ) : Prop :=
  ∃ c' : ℝ, Packet8UVYLimitsMeasuredAt D c c'

/-- Forgetting measurability recovers the earlier two-step limit clause. -/
theorem Packet8UVYLimitsMeasured.toOriginal {D : AdaptedInfraredCutoffData} {c : ℝ}
    (h : Packet8UVYLimitsMeasured D c) : Packet8UVYLimits D c := by
  obtain ⟨c', hc⟩ := h
  obtain ⟨hc', hcc', YL, Yinf, _, _, hN, hL⟩ := hc
  exact ⟨c', hc', hcc', YL, Yinf, hN, hL⟩

/-- The quadratic part of `lem:gaussian-uv-input`. The Y majorant is
the named proof-derived h=0 corollary; only the limit clause is
strengthened by D1 measurability. The finite-cutoff analytic bridge remains
the separate proof target. -/
def Packet8GaussianUVInputMeasured (D : AdaptedInfraredCutoffData) : Prop :=
  Packet8UVScalarJointAnalytic D ∧
    ∃ c γ C : ℝ, 0 < c ∧ 0 < γ ∧ 0 < C ∧
      Packet8UVYBoundAt D c γ C ∧ Packet8UVYLimitsMeasured D c

theorem Packet8GaussianUVInputMeasured.toOriginal {D : AdaptedInfraredCutoffData}
    (h : Packet8GaussianUVInputMeasured D) : Packet8GaussianUVInput D := by
  obtain ⟨hA, c, γ, C, hc, hγ, hC, hB, hL⟩ := h
  exact ⟨hA, c, γ, C, hc, hγ, hC, hB, hL.toOriginal⟩

/-! ### Exact -to-physical normalization -/

/-- The determinant `Δ` of the oriented chart. It is positive for every
 datum. -/
noncomputable def packet8UVDiscriminant (D : AdaptedInfraredCutoffData) : ℝ :=
  (referenceLatticeOrientedMatrix D).det

theorem packet8UVDiscriminant_pos (D : AdaptedInfraredCutoffData) :
    0 < packet8UVDiscriminant D := referenceLatticeOriented_det_pos D

/-- The exact coefficient conversion at physical order `g^r J^m`:
`u = g/Δ`, `Z = 1`, and each density insertion contributes
`Δ^(-1/2)`, hence the factor `Δ^(-r-m/2)`. -/
noncomputable def packet8UVPhysicalOrderFactor (D : AdaptedInfraredCutoffData)
    (r m : ℕ) : ℝ :=
  Real.rpow (packet8UVDiscriminant D) (-(r : ℝ) - (m : ℝ) / 2)

/-- A physical coupling radius is transported into the native variable `u`
by the exact relation `g = Δ u`; no D-dependent factor is hidden in a
generic majorant constant. -/
def Packet8UVRadiusTransport (D : AdaptedInfraredCutoffData) (γg γu : ℝ) : Prop :=
  0 < γg ∧ 0 < γu ∧ γg ≤ packet8UVDiscriminant D * γu

/-! ### D2: higher scalar orders and the f ≥ 2 dictionary -/

/-- The mixed finite-cutoff coefficient at the objects, including the
exact conversion factor. The source profiles are plane waves at the
retained transfer labels; the total transfer is zero. -/
noncomputable def packet8UVPhysicalScalarCoefficient (D : AdaptedInfraredCutoffData)
    (r m : ℕ) (L : ℝ) (N : ℤ) (ω : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ) : ℂ :=
  let Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ :=
    fun i => packet8UVPlaneWave L (ω i) (packet8UVTransfer D L (n i))
  (packet8UVPhysicalOrderFactor D r m : ℂ) *
    (((r.factorial : ℂ)⁻¹) * ((m.factorial : ℂ)⁻¹) *
      (iteratedDeriv r
        (fun u : ℂ => iteratedFDeriv ℂ m
          (fun t : Fin m → ℂ => packet8UVScalarN D u Jhat L N t)
          0 (fun i : Fin m => Pi.single i (1 : ℂ))) 0))

/-- The Fourier kernel of the finite-cutoff scalar coefficient, summed over
the finite box of retained transfers whose total momentum is zero. This is
finite by construction, with no `tsum` junk value. -/
noncomputable def packet8UVPhysicalScalarKernel (D : AdaptedInfraredCutoffData)
    (r m : ℕ) (L : ℝ) (N : ℤ) (ω : Fin m → ℤˣ) (z : Fin m → ℝ × ℝ) : ℂ := by
  classical
  let box : Finset (Fin m → ℤ × ℤ) :=
    (Finset.univ.pi (fun _ : Fin m => packet8UVBox L N)).image
      (fun q i => q i (Finset.mem_univ i))
  let zeroTransfer := box.filter (fun q : Fin m → ℤ × ℤ => ∑ i, q i = 0)
  exact ((L : ℂ) ^ (2 * m))⁻¹ * ∑ q ∈ zeroTransfer,
    packet8UVPhysicalScalarCoefficient D r m L N ω q *
      Complex.exp (Complex.I * (((2 * Real.pi / L) *
        (Finset.univ.sum fun i : Fin m =>
          ((q i).1 : ℝ) * (z i).1 + ((q i).2 : ℝ) * (z i).2) : ℝ) : ℂ))

/-- The planar spatial weight in `eq:reference-uv-endpoint`, using the
`s₀ = 1` Steiner length in the physical coordinates. -/
noncomputable def packet8UVPhysicalOrderWeight (D : AdaptedInfraredCutoffData)
    (c : ℝ) (m : ℕ) (z : Fin m → ℝ × ℝ) : ℝ :=
  referenceUV_steinerWeight c
    (Finset.univ.image (fun i => packet8UVLengthUnit D • z i))

/-- The order-`m` weighted norm on the canonical torus cell. -/
noncomputable def packet8UVPhysicalOrderNorm (D : AdaptedInfraredCutoffData)
    (c L : ℝ) (m : ℕ) (K : (Fin m → ℝ × ℝ) → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in Set.pi Set.univ (fun _ : Fin m =>
    Set.Ico (-(L / 2)) (L / 2) ×ˢ Set.Ico (-(L / 2)) (L / 2)),
      ‖K z‖ₑ * ENNReal.ofReal (referenceUV_steinerWeight c
        (Finset.univ.image (fun i =>
          referenceUV_toSquareTorus (packet8UVTorusSize D L)
            (packet8UVLengthUnit D • z i))))

/-- The scalar order-`m` majorant on every admissible finite cutoff.
For `m ≥ 3`, the entire coupling-order sum is bounded by `C b^(-m)`;
all chirality and retained transfer lists with total transfer zero are
covered. The physical coefficients already contain the exact
`Δ^(-r-m/2)` factor. The endpoint weight exponent is the common `c`, fixed
before the volume, cutoff and degree quantifiers (Lemma 5.49 [`lem:gaussian-uv-input`]). -/
def Packet8UVScalarOrderBoundAt (D : AdaptedInfraredCutoffData)
    (b γ c C : ℝ) : Prop :=
  0 < b ∧ 0 < γ ∧ 0 < c ∧ 0 < C ∧
    ∀ L : ℝ, 8 ≤ packet8UVTorusSize D L → ∀ N : ℤ,
      packet7InitialRadius D ≤ gmt20NativeUVRadius N →
      ∀ m : ℕ, 3 ≤ m → ∀ (ω : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ),
        (∑ i, n i) = 0 →
        ∑' r : ℕ, ENNReal.ofReal γ ^ r *
          packet8UVPhysicalOrderNorm D c L m
            (packet8UVPhysicalScalarKernel D r m L N ω) ≤
          ENNReal.ofReal (C * b⁻¹ ^ m)

/-- The derivative-first two-step limits of the higher scalar kernels. One
smaller spatial exponent works before the quantifiers over `m` and the
coupling order. Both limit kernels are a.e. strongly measurable, so the
weighted `lintegral` clauses are substantive (Lemma 5.49 [`lem:gaussian-uv-input`]). -/
def Packet8UVScalarOrderLimitsAt (D : AdaptedInfraredCutoffData)
    (c c' : ℝ) : Prop :=
  0 < c' ∧ c' < c ∧
    ∀ m : ℕ, 3 ≤ m → ∀ r : ℕ,
      ∀ (ω : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ), (∑ i, n i) = 0 →
      ∃ (YL : ℝ → (Fin m → ℝ × ℝ) → ℂ) (Yinf : (Fin m → ℝ × ℝ) → ℂ),
        (∀ L, AEStronglyMeasurable (YL L) volume) ∧
        AEStronglyMeasurable Yinf volume ∧
        (∀ L : ℝ, 8 ≤ packet8UVTorusSize D L →
          Tendsto (fun N : ℤ => packet8UVPhysicalOrderNorm D c' L m
            (fun z => packet8UVPhysicalScalarKernel D r m L N ω z - YL L z))
            atTop (𝓝 0)) ∧
        ∀ R : ℝ, 0 < R →
          Tendsto (fun L : ℝ => ∫⁻ z in Metric.ball (0 : Fin m → ℝ × ℝ) R,
            ‖YL L z - Yinf z‖ₑ * ENNReal.ofReal
              (packet8UVPhysicalOrderWeight D c' m z)) atTop (𝓝 0)

def Packet8UVScalarOrderLimits (D : AdaptedInfraredCutoffData) (c : ℝ) : Prop :=
  ∃ c' : ℝ, Packet8UVScalarOrderLimitsAt D c c'

/-- Per-volume vacuum zero-freeness for the finite UV increment, on one
disc in the native coupling `u` (the proof of Lemma 5.49 [`lem:gaussian-uv-input`], 10805--10806). -/
def Packet8UVVacuumZeroFree (D : AdaptedInfraredCutoffData) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ L : ℝ, 8 ≤ packet8UVTorusSize D L → ∀ N : ℤ,
    packet7InitialRadius D ≤ gmt20NativeUVRadius N → ∀ u : ℂ, ‖u‖ < γ →
      scalarPart (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian u (Fin.elim0) L N (Fin.elim0)) ≠ 0

/-- The finite-cutoff order-one vanishing clause (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]), kept
as a proof target so the totalized derivative cannot stand in for parity. -/
def Packet8UVOrderOneVanishing (D : AdaptedInfraredCutoffData) : Prop :=
  ∀ L : ℝ, 8 ≤ packet8UVTorusSize D L → ∀ N : ℤ,
    packet7InitialRadius D ≤ gmt20NativeUVRadius N → ∀ r : ℕ,
      ∀ (ω : ℤˣ) (n : ℤ × ℤ),
        packet8UVPhysicalScalarCoefficient D r 1 L N (fun _ => ω) (fun _ => n) = 0

/-- The f≥2 dictionary required to move from unrestricted canonical-torus
position kernels satisfying `eq:reference-uv-endpoint` to the retained-mode
 coefficients. Its Fourier side is the `basis.repr` coefficient of
`logNormalized (gmt20SignedUVWeight ...)` at finite `N`; it is a distinct
producer obligation, not implied by the quadratic Y clauses. -/
abbrev Packet8UVCanonicalKernelFamily (D : AdaptedInfraredCutoffData) :=
  ∀ (f m : ℕ), 2 ≤ f → ∀ r : ℕ, ∀ L : ℝ, ∀ N : ℤ,
    VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ

/-- The total-variation norm with the endpoint weight, on the canonical
square torus (Lemma 5.49 [`lem:gaussian-uv-input`]). -/
noncomputable def packet8UVCanonicalKernelNorm {I : Type*} [Fintype I]
    (L κ : ℝ) [Fact (0 < L)] (W : VectorMeasure (I → ℝ × ℝ) ℂ) : ℝ≥0∞ :=
  ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂W.variation

/-- The f≥2 finite-cutoff kernels obey the joint majorant in
`eq:reference-uv-endpoint`; constants precede volume, cutoff and all degrees. -/
def Packet8UVCanonicalEndpointAt (D : AdaptedInfraredCutoffData)
    (K : Packet8UVCanonicalKernelFamily D) (a b γ c C : ℝ) : Prop :=
  ∀ L : ℝ, (hL : 0 < L) → 8 ≤ packet8UVTorusSize D L → ∀ N : ℤ,
    packet7InitialRadius D ≤ gmt20NativeUVRadius N →
    (letI : Fact (0 < L) := ⟨hL⟩
     (∑' f : ℕ, ∑' m : ℕ, ∑' r : ℕ,
        if hf : 2 ≤ f then
          ENNReal.ofReal a ^ f * ENNReal.ofReal b ^ m * ENNReal.ofReal γ ^ r *
            packet8UVCanonicalKernelNorm L c (K f m hf r L N)
        else 0) ≤ ENNReal.ofReal C)

/-- Every canonical kernel is rooted at one field occurrence, giving the
per-unit-translation-volume convention of the source norm. -/
def Packet8UVCanonicalKernelsAnchored (D : AdaptedInfraredCutoffData)
    (K : Packet8UVCanonicalKernelFamily D) : Prop :=
  ∀ f m (hf : 2 ≤ f) r L N,
    ∀ᵐ x ∂(K f m hf r L N).variation,
      x (Sum.inl (⟨0, by omega⟩ : Fin f)) = (0, 0)

/-- The retained-mode coefficient, including its coupling and source
Taylor factorials but before the physical `Δ` conversion. -/
noncomputable def packet8UVCanonicalLogCoefficient (D : AdaptedInfraredCutoffData)
    (f m r : ℕ) (L : ℝ) (N : ℤ)
    (ω : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) : ℂ :=
  let Jhat : Fin m → ℤˣ → ℝ × ℝ → ℂ :=
    fun i => packet8UVPlaneWave L (ω i) (packet8UVTransfer D L (n i))
  ((r.factorial : ℂ)⁻¹) * ((m.factorial : ℂ)⁻¹) *
    iteratedDeriv r (fun u : ℂ => iteratedFDeriv ℂ m
      (fun t : Fin m → ℂ => (basis _).repr (logNormalized
        (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
          (packet7InitialRadius D) packet7Gaussian u Jhat L N t)) S)
      0 (fun i => Pi.single i (1 : ℂ))) 0

/-- A field generator index determines its canonical antiperiodic frequency,
with the sign fixed by the `φ⁻, φ⁺` order in `phiIdx`. -/
noncomputable def packet8UVCanonicalFieldFrequency (D : AdaptedInfraredCutoffData)
    (L : ℝ) (i : Fin (2 * irDim (packet7InitialRadius D) L)) : ℝ × ℝ :=
  let a := (irEquiv (packet7InitialRadius D) L).symm ⟨i.val / 2, by omega⟩
  let k := adaptedMode L a.1.1
  if i.val % 2 = 0 then -k else k

/-- The Fourier identity tying every ordered canonical kernel to the
`basis.repr` coefficient of the finite-cutoff logarithm at its actual
retained field and density-transfer modes. -/
def Packet8UVCanonicalFourierIdentity (D : AdaptedInfraredCutoffData)
    (K : Packet8UVCanonicalKernelFamily D) : Prop :=
  ∀ L : ℝ, 0 < L → 8 ≤ packet8UVTorusSize D L → ∀ N : ℤ,
    packet7InitialRadius D ≤ gmt20NativeUVRadius N →
    ∀ f m (hf : 2 ≤ f) r (ω : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ),
      (∀ i, n i ∈ packet8UVBox L N) →
      ∀ (S : Finset (Fin (4 * irDim (packet7InitialRadius D) L)))
        (fieldIndex : Fin f → Fin (2 * irDim (packet7InitialRadius D) L)),
        S.card = f →
        Finset.univ.image (fun i => Fin.castLE (by omega) (fieldIndex i)) = S →
        (∑ i : Fin f, packet8UVCanonicalFieldFrequency D L (fieldIndex i)) +
          (∑ i : Fin m, (2 * Real.pi / L * (n i).1, 2 * Real.pi / L * (n i).2)) = 0 →
        let q : (Fin f ⊕ Fin m) → ℝ × ℝ := fun i =>
          match i with
          | Sum.inl j => packet8UVCanonicalFieldFrequency D L (fieldIndex j)
          | Sum.inr j => (2 * Real.pi / L * (n j).1, 2 * Real.pi / L * (n j).2)
        packet8UVCanonicalLogCoefficient D f m r L N ω n S =
          (let phase := fun x => Complex.exp (Complex.I * (Finset.univ.sum
            fun i : Fin f ⊕ Fin m =>
              (q i).1 * (x i).1 + (q i).2 * (x i).2 : ℝ))
           (∫ᵛ x, (phase x).re ∂•(K f m hf r L N)) +
             Complex.I * (∫ᵛ x, (phase x).im ∂•(K f m hf r L N)) )

/-- The f≥2 dictionary: a canonical-torus kernel family obeying the full
endpoint budget and whose retained-mode Fourier coefficients are exactly the
finite-N logarithm coefficients. This is a named producer obligation. -/
def Packet8UVFGeTwoKernelDictionaryAt (D : AdaptedInfraredCutoffData)
    (a b γ c C : ℝ) : Prop :=
  ∃ K : Packet8UVCanonicalKernelFamily D,
    Packet8UVCanonicalEndpointAt D K a b γ c C ∧
    Packet8UVCanonicalKernelsAnchored D K ∧
    Packet8UVCanonicalFourierIdentity D K

/-- The f≥2 dictionary, for a prescribed fermion fugacity `a`, to canonical
torus kernels with the endpoint budget and exact retained-mode Fourier data. -/
def Packet8UVFGeTwoKernelDictionary (D : AdaptedInfraredCutoffData)
    (a : ℝ) : Prop :=
  0 < a → ∃ b γ c C : ℝ, 0 < b ∧ 0 < γ ∧ 0 < c ∧ 0 < C ∧
    Packet8UVFGeTwoKernelDictionaryAt D a b γ c C

/-! ### D3: compact-family uniformity -/

/-- Uniform Gaussian UV data only for a compact set of oriented chart
matrices and length parameters, with determinant bounded below. The common
`b, γ, c, c', C` precede every member index (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). -/
def Packet8GaussianUVInputOnCompact {ι : Type*}
    (D : ι → AdaptedInfraredCutoffData) (S : Set ι)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ × ℝ)) (a : ℝ) : Prop :=
  IsCompact K ∧ (∀ i ∈ S,
    (referenceLatticeOrientedMatrix (D i), (D i).shell.dStar.val) ∈ K) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ S,
      δ ≤ (referenceLatticeOrientedMatrix (D i)).det) ∧
    0 < a ∧ ∃ b γ c c' C : ℝ,
      0 < b ∧ 0 < γ ∧ 0 < c' ∧ c' < c ∧ 0 < c ∧ 0 < C ∧
      ∀ i ∈ S,
        Packet8UVScalarJointAnalytic (D i) ∧
        Packet8UVYBoundAt (D i) c γ C ∧ Packet8UVYLimitsMeasuredAt (D i) c c' ∧
        Packet8UVScalarOrderBoundAt (D i) b γ c C ∧
        Packet8UVScalarOrderLimitsAt (D i) c c' ∧
        Packet8UVVacuumZeroFree (D i) γ ∧
        Packet8UVOrderOneVanishing (D i) ∧
        Packet8UVFGeTwoKernelDictionaryAt (D i) a b γ c C

end TiltedIsing.Impl.RG.Weak51

end
