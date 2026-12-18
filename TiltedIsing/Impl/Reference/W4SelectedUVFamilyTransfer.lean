-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4OrdinarySeedCap
public import TiltedIsing.Impl.Reference.C3SeedSelectedMomentum
public import TiltedIsing.Impl.Reference.C3SelectedSeedKinetic
import TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness
import Mathlib.Tactic

/-! # Transfer from the sampled-seed family to the selected ordinary UV orders

Two families of ordinary plane orders with the geometric cutoff estimate and the volume limit at
the common width are equal as vector measures (`packet7C3Seed_plane_eq_of_iteratedCutoffLimits`),
not merely in their evaluated integrals. Hence every statement of the sampled-seed theorems of
the selected C.3 restart holds for `selectedOrdinaryUVEndpoint` on the range of selected members
where those theorems apply. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal Topology

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
  {s : {v : ℝ // 0 < v}}

/-- Any family of ordinary plane orders with the geometric cutoff estimate and the volume limit,
evaluated at the selected width, equals the orders of the selected UV producer. -/
theorem selectedOrdinaryUVOrders_eq_of_geometricLimits
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    {K' : Set ℝ} (hpos' : K' ⊆ Ioi 0)
    (V' : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K' → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hV' : ∀ f (hf : 2 ≤ f) α,
      let j : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
      ∃ (U : K' → Ici (1 : ℝ) → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (A δ : ℝ≥0∞), A ≠ ⊤ ∧ 0 < δ ∧
        (∀ (w : K') (L : Ici (1 : ℝ)) top M,
          let hL := zero_lt_one.trans_le L.property
          letI _positivePeriod : Fact (0 < L.val) := ⟨hL⟩
          (∑' r, δ^r * VectorMeasure.etvDist (U w L r)
            (nativeUVC3TopCoefficient L w hL (hpos' w.property) top 0 M r Fin.elim0 α j)) ≤
              A * (3/4 : ℝ≥0∞)^M) ∧
        (∀ r ε, 0 < ε → ∀ᶠ L in (atTop : Filter (Ici (1 : ℝ))), ∀ w : K',
          VectorMeasure.etvDist (U w L r) (V' f hf α w r) ≤ ε))
    (w' : K') (hw' : (w' : ℝ) = packet7InitialRadius (packet7C3SelectedChart P i) / 2)
    (f : ℕ) (hf : 2 ≤ f) (α : Fin f → Bool × Bool) (r : ℕ) :
    selectedOrdinaryUVOrders P i f hf α r = V' f hf α w' r := by
  classical
  obtain ⟨wv, hwmem⟩ := w'
  dsimp only at hw'
  let K : Set ℝ := Icc (s.val / (4 * (1 + b * s.val))) (1 / 2)
  let hq := (selectedNativeUV_positivePlaneMass P 1 one_pos).choose_spec.2
  let hd := hq.choose_spec.2
  let hC := hd.choose_spec.2
  let V := hC.choose_spec.2.choose
  have hspec := hC.choose_spec.2.choose_spec
  have hmem := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hEq : selectedOrdinaryUVOrders P i f hf α r =
      V f 0 hf Fin.elim0 α ⟨packet7InitialRadius (packet7C3SelectedChart P i) / 2, hmem⟩ r := rfl
  rw [hEq]
  obtain ⟨U, B, δ, hB, hδ, hCut, hVol, _⟩ := hspec.1 f 0 hf Fin.elim0 α
  obtain ⟨U', A', δ', hA', hδ', hCut', hVol'⟩ := hV' f hf α
  subst hw'
  let t : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let j : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
  let C₀ (L : Ici (1 : ℝ)) (M k : ℕ) :=
    let hL := zero_lt_one.trans_le L.property
    let positivePeriod : Fact (0 < L.val) := ⟨hL⟩
    nativeUVC3TopCoefficient L (packet7InitialRadius (packet7C3SelectedChart P i) / 2) hL
      ((hpos' hwmem)) t 0 M k Fin.elim0 α j
  let periodNonempty : Nonempty (Ici (1 : ℝ)) := ⟨⟨1, le_rfl⟩⟩
  apply packet7C3Seed_plane_eq_of_iteratedCutoffLimits
    (atTop : Filter (Ici (1 : ℝ))) (fun L M => C₀ L M r)
    (fun L => U ⟨_, hmem⟩ L r) (fun L => U' ⟨_, hwmem⟩ L r)
  · exact fun L => packet7C3Seed_orderCutoff_tendsto_of_geometric
      (U ⟨_, hmem⟩ L) (C₀ L) hδ hB (hCut ⟨_, hmem⟩ L t) r
  · exact fun L => packet7C3Seed_orderCutoff_tendsto_of_geometric
      (U' ⟨_, hwmem⟩ L) (C₀ L) hδ' hA' (hCut' ⟨_, hwmem⟩ L t) r
  · exact ENNReal.tendsto_nhds_zero.mpr fun e he => (hVol r e he).mono fun _ h => h _
  · exact ENNReal.tendsto_nhds_zero.mpr fun e he => (hVol' r e he).mono fun _ h => h _

private theorem referenceUV_sumCoefficients_congr {X : Type*} [MeasurableSpace X]
    (A A' : ℕ → VectorMeasure X ℂ) (hAA : A = A')
    (h : (∑' n, (A n).variation Set.univ) ≠ ⊤) (h' : (∑' n, (A' n).variation Set.univ) ≠ ⊤) :
    referenceUV_sumCoefficients A h = referenceUV_sumCoefficients A' h' := by
  subst hAA
  rfl

/-- The selected endpoint is the physical factor times the order series of any family of orders
that agrees with the selected orders at the selected width. -/
theorem selectedOrdinaryUVEndpoint_eq_of_orders
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    {K' : Set ℝ}
    (V' : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K' → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (w' : K')
    (hOrd : ∀ f (hf : 2 ≤ f) α r, selectedOrdinaryUVOrders P i f hf α r = V' f hf α w' r)
    (hfinite : ∀ f α, (∑' r : ℕ,
      ((g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)) ^ (r + 1) •
        (if hf : 2 ≤ f then V' f hf α w' (r + 1) else 0)).variation Set.univ) ≠ ⊤) :
    selectedOrdinaryUVEndpoint P i g = fun f α =>
      (packet7C3SeedPhysicalFactor (packet7C3SelectedChart P i) f : ℂ) •
        referenceUV_sumCoefficients (fun r : ℕ =>
          (g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)) ^ (r + 1) •
            (if hf : 2 ≤ f then V' f hf α w' (r + 1) else 0)) (hfinite f α) := by
  classical
  funext f α
  unfold selectedOrdinaryUVEndpoint
  dsimp only
  by_cases hf : 2 ≤ f
  · simp only [hf, dite_true]
    have hA : (fun r : ℕ => (g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)) ^ (r + 1) •
        selectedOrdinaryUVOrders P i f hf α (r + 1)) = fun r : ℕ =>
        (g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)) ^ (r + 1) •
          V' f hf α w' (r + 1) := by
      funext r
      rw [hOrd]
    have hfin' := hfinite f α
    simp only [hf, dite_true] at hfin'
    rw [dif_pos (by simp only [hOrd]; exact hfin')]
    congr 1
    exact referenceUV_sumCoefficients_congr _ _ hA _ _
  · simp only [hf, dite_false, smul_zero]
    rw [referenceUV_sumCoefficients_eq_zero _ _ (fun _ => rfl), smul_zero]

/-- The selected zeroth native ratio is the kinetic ratio of the C.3 restart. -/
theorem packet7C3SelectedNativeRatios_zero (G : AdaptedInfraredCutoffData) (g : ℂ) :
    packet7C3SelectedNativeRatios G g 0 =
      (packet7C3Parameters G).scalarRatio (limitLocalValues (packet7InitialRadius G)
        (gmt20NativeUVRestart (packet7C3Parameters G) packet7C3UVProfile
          (packet7InitialRadius G) packet7Gaussian g)) := by
  dsimp [packet7C3SelectedNativeRatios]
  rw [gmt20NativePotential]

/-- Exact momentum support, finiteness and the norm cap of the sampled seed of the selected
endpoint, on the small members of the selected C.3 restart. -/
theorem selectedOrdinaryUVSeed_exactMomentumSupport
    (support ρ : ℝ) (hsupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ η R C : ℝ, 0 < η ∧ 0 < R ∧ 0 < C ∧
        ∀ i : W.weights × DressedSourceParameter s.val b, ∀ g : ℂ, ‖g‖ ≤ R →
          let G := packet7C3SelectedChart P i
          let ν := selectedOrdinaryUVEndpoint P i g
          let ζ := 1 + packet7C3SelectedNativeRatios G g 0
          let N := packet7C3OrdinaryPhysicalCoefficients G ν
          ((o4PretrimEndpoint G N).normalize ζ).FiniteAt η ρ (infraredScale G.shell 0) ∧
          (∀ n β, IsFiniteMeasure (referencePlanar_endpointMarks N n β).variation ∧
            ∀ᵐ x ∂(referencePlanar_endpointMarks N n β).variation, x 0 = 0) ∧
          (packet7C3SampledOrdinarySeed G ν ζ).ExactMomentumSupport
            (jetEnlargedSamplingRadius G 0) ∧
          (packet7C3SampledOrdinarySeed G ν ζ).IsIrrelevant ∧
          (packet7C3SampledOrdinarySeed G ν ζ).normAt η ρ (s.val / 2) ≤
            ENNReal.ofReal (C * ‖g‖) := by
  obtain ⟨S, d, D, hS, hd, hD, H⟩ :=
    packet7C3Selected_sampledOrdinarySeed_exactMomentumSupport support ρ hsupport hρ
  refine ⟨S, hS, ?_⟩
  intro W s b P hs
  obtain ⟨η, R, C, hη, hR, hC, V, hV, hSeed⟩ := H W s b P hs
  refine ⟨η, R, C, hη, hR, hC, ?_⟩
  intro i g hg
  obtain ⟨hmem, hG⟩ := hSeed i
  obtain ⟨hfinite, hmain⟩ := hG g hg
  have hpos : Icc (s.val / 2 / Real.sqrt D) (s.val / 2 / Real.sqrt d) ⊆ Ioi 0 := fun _ h =>
    (div_pos (half_pos s.property) (Real.sqrt_pos.mpr hD)).trans_le h.1
  have hOrd := fun f hf α r => selectedOrdinaryUVOrders_eq_of_geometricLimits P i hpos V
    (fun f hf α => hV f hf α) ⟨_, hmem⟩ rfl f hf α r
  have hν := selectedOrdinaryUVEndpoint_eq_of_orders P i g V ⟨_, hmem⟩ hOrd (by
    intro f α
    simpa only using hfinite f α)
  dsimp only at hmain ⊢
  rw [hν, packet7C3SelectedNativeRatios_zero]
  exact hmain

/-- The sampled seed of the selected endpoint has the prescribed quartic readout and the kinetic
slope of the positive-chirality flavors, on the small members of the selected C.3 restart. The
mass-zero clause and the gradient clause of the remaining flavors are not part of this
statement. -/
theorem selectedOrdinaryUVSeed_withKineticAndQuartic
    (support ρ : ℝ) (hsupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ η R C : ℝ, 0 < η ∧ 0 < R ∧ 0 < C ∧
        ∀ i : W.weights × DressedSourceParameter s.val b, ∀ g : ℂ, ‖g‖ ≤ R →
          let G := packet7C3SelectedChart P i
          let Q := packet7C3Parameters G
          let c := packet7InitialRadius G
          let ν := selectedOrdinaryUVEndpoint P i g
          let ζ := 1 + packet7C3SelectedNativeRatios G g 0
          let N := packet7C3OrdinaryPhysicalCoefficients G ν
          (packet7C3SampledOrdinarySeed G ν ζ).IsIrrelevant ∧
          (packet7C3SampledOrdinarySeed G ν ζ).normAt η ρ (s.val / 2) ≤
            ENNReal.ofReal (C * ‖g‖) ∧
          (((o4PretrimEndpoint G N).normalize ζ).localReadout
            (infraredScale G.shell 0)).quartic = packet7C3ComplexQuartic G 0 g ∧
          ∀ a : Fin 2, referenceLatticeOrientedFlavor G a = 0 →
            HasDerivAt (fun t : ℝ => (o4PretrimEndpoint G N).symbol 1 (jetQuadraticLabels a)
              (fun _ => Q.chart (0, t)))
              (-((limitLocalValues c (gmt20NativeUVRestart
                Q packet7C3UVProfile c packet7Gaussian g)).grad 1).2) 0 := by
  obtain ⟨S, d, D, hS, hd, hD, H⟩ :=
    packet7C3Selected_sampledOrdinarySeed_withKineticAndQuartic support ρ hsupport hρ
  refine ⟨S, hS, ?_⟩
  intro W s b P hs
  obtain ⟨η, R, C, hη, hR, hC, V, hV, hSeed⟩ := H W s b P hs
  refine ⟨η, R, C, hη, hR, hC, ?_⟩
  intro i g hg
  obtain ⟨hmem, hG⟩ := hSeed i
  obtain ⟨hfinite, hmain⟩ := hG g hg
  have hpos : Icc (s.val / 2 / Real.sqrt D) (s.val / 2 / Real.sqrt d) ⊆ Ioi 0 := fun _ h =>
    (div_pos (half_pos s.property) (Real.sqrt_pos.mpr hD)).trans_le h.1
  have hOrd := fun f hf α r => selectedOrdinaryUVOrders_eq_of_geometricLimits P i hpos V
    (fun f hf α => hV f hf α) ⟨_, hmem⟩ rfl f hf α r
  have hν := selectedOrdinaryUVEndpoint_eq_of_orders P i g V ⟨_, hmem⟩ hOrd (by
    intro f α
    simpa only using hfinite f α)
  dsimp only at hmain ⊢
  rw [hν, packet7C3SelectedNativeRatios_zero]
  exact hmain

end TiltedIsing.Impl.Reference.Packet7R1
