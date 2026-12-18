-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorPrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFixedTorusFibreVariation
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedBranchCutoff
import all TiltedIsing.Impl.RG.SelectedFiniteWindowFixedTorusFibreVariation
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowFixedPeriodContactLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedCutoffLimit

/-! # Signed one-mark receiving fibres through the fixed-period cutoff limit -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract.MarkedSuccessor

open TiltedIsing.Impl.Reference Packet7R1

/-- The physical retained one-mark cuts use the exact incoming ratio
and prepared words at each finite cutoff. Their cutoff limits keep the
same ordered allocations and retained contractions. -/
theorem raw_cutoff_tendsto_of_words
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (g : ℝ) (j : ℕ)
    (z₀ : ℂ) (hz₀ : ‖z₀‖ < 1/2) (U : ℕ → SelectedPlaneWords) (V : SelectedPlaneWords)
    (col : Fin 1 → Fin 3) (p : Cut) :
    let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
    let T := packet7InitialRadius D/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let alloc : Fin 1 → Fin (p.1+1) := fun _ => p.2.1
    let keep := finiteWindowAllocationSlots alloc
    let Y (W : SelectedPlaneWords) (k : Fin (p.1+1)) :=
      W (p.2.2.1 k).1.val (finiteWindowAllocationDegree alloc k) (p.2.2.1 k).2
        (fun l => col (keep.symm ⟨k,l⟩))
    Tendsto (fun N => zAt (w N) g j) atTop (𝓝 z₀) →
    (∀ᶠ N in atTop, ∀ k, IsFiniteMeasure (Y (U N) k).variation) →
    (∀ k, Tendsto (fun N => VectorMeasure.etvDist (Y (U N) k) (Y V k)) atTop (𝓝 0)) →
    Tendsto (fun N => VectorMeasure.etvDist
      (raw (selectedTorusGeometryAtRatio D (zAt (w N) g j) j L) (U N) col p)
      (raw (selectedTorusGeometryAtRatio D z₀ j L) V col p)) atTop (𝓝 0) := by
  classical
  intro w T alloc keep Y hRatio hFinite hLim
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI (k : Fin (p.1+1)) : IsFiniteMeasure (Y V k).variation := by
    obtain ⟨N,hN,hD⟩ := (hFinite.and ((hLim k).eventually_lt_const ENNReal.zero_lt_top)).exists
    letI := hN k
    apply finiteVariation_of_etvDist_lt_top _ (Y (U N) k)
    rwa [VectorMeasure.etvDist_comm]
  let U' (N : ℕ) := if ∀ k, IsFiniteMeasure (Y (U N) k).variation then U N else V
  letI : ∀ (N : ℕ) (k : Fin (p.1+1)), IsFiniteMeasure ((Y ∘ U') N k).variation := by
    intro N k
    change IsFiniteMeasure (Y (U' N) k).variation
    by_cases h : ∀ k, IsFiniteMeasure (Y (U N) k).variation
    · simpa only [U', if_pos h] using h k
    · rw [show U' N = V from if_neg h]
      infer_instance
  have hAgree : U' =ᶠ[atTop] U := hFinite.mono fun N hN => if_pos hN
  have h := finiteWindowRetainedCut_etvDist_tendsto_of_cutoff_and_ratio D hL j
    (fun N => zAt (w N) g j) z₀ hz₀ hRatio (cut p) 0 (inputDirs p) keep
    ((p.1+1 : ℂ)⁻¹) (Y ∘ U') (Y V)
    (fun k => (hLim k).congr' (hAgree.symm.mono fun N hN => by simp only [Function.comp_apply,hN]))
  exact h.congr' (hAgree.mono fun N hN => by
    simp only [Function.comp_apply,hN,raw]
    rfl)

/-- Passing to the cutoff-free raw cuts preserves the price used at
the finite cutoffs, in the fixed period's engineering weight. -/
theorem rawPrice_le_of_cutoff
    {ι : Type*} {l : Filter ι} [l.NeBot] (T κ R a : ℝ) [Fact (0 < R*T)]
    (G : ι → NativePositionShellGeometry) (G₀ : NativePositionShellGeometry)
    (U : ι → SelectedPlaneWords) (V : SelectedPlaneWords) (col : Fin 1 → Fin 3) (e : Cut → ℝ≥0∞)
    (hPrice : ∀ᶠ t in l, ∀ p, nativeJetMass T κ a R R ((cut p).directions (inputDirs p))
      (raw (G t) (U t) col p) ≤ e p)
    (hRaw : ∀ p, Tendsto (fun t => VectorMeasure.etvDist (raw (G t) (U t) col p)
      (raw G₀ V col p)) l (𝓝 0)) (p : Cut) :
    nativeJetMass T κ a R R ((cut p).directions (inputDirs p)) (raw G₀ V col p) ≤ e p :=
  nativeJetMass_limit_le_of_fixedTorus_etvDist (cut p).degree_pos T κ a R ((cut p).directions (inputDirs p))
    (fun t => raw (G t) (U t) col p) (raw G₀ V col p) (e p)
    (hPrice.mono fun _ h => h p) (hRaw p)

/-- At fixed period, the same priced cutoff sequence gives both the
divided Taylor branch limits and the signed aggregate atom limits. -/
theorem row_cutoff_tendsto_of_rawLimits
    {ι : Type*} {l : Filter ι} (T κ R a : ℝ) (hT : 0 < T) (hκ : 0 < κ)
    (hR : 0 < R) (ha : 0 < a)
    (G : ι → NativePositionShellGeometry) (G₀ : NativePositionShellGeometry)
    (U : ι → SelectedPlaneWords) (V : SelectedPlaneWords) (col : Fin 1 → Fin 3)
    (z : ι → ℂ) (z₀ : ℂ) (hz : Tendsto z l (𝓝 z₀)) (hζ₀ : 1+z₀ ≠ 0)
    (e : Cut → ℝ≥0∞) (he : (∑' p, e p) < ⊤)
    (hMoving : ∀ t p, IsFiniteMeasure (raw (G t) (U t) col p).variation)
    (hFixed : ∀ p, IsFiniteMeasure (raw G₀ V col p).variation)
    (hRaw : ∀ p, Tendsto (fun t => VectorMeasure.etvDist (raw (G t) (U t) col p)
      (raw G₀ V col p)) l (𝓝 0)) :
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let H := nativePositionTrimGeometryT T R hR
    (∀ᶠ t in l, ‖(1+z t)⁻¹‖ₑ ≤ 2 ∧
      ∀ p, nativeJetMass T κ a R R ((cut p).directions (inputDirs p)) (raw (G t) (U t) col p) ≤ e p) →
    ∀ p, Tendsto (fun t => VectorMeasure.etvDist (row (G t) H (1+z t) (U t) col p)
      (row G₀ H (1+z₀) V col p)) l (𝓝 0) := by
  intro H hPrice p
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  rcases p with ⟨p,b⟩ | lab
  · letI (t : ι) : IsFiniteMeasure (raw (G t) (U t) col p).variation := hMoving t p
    letI : IsFiniteMeasure (raw G₀ V col p).variation := hFixed p
    exact nativePositionTrimBranch_cutoff_tendsto_of_etvDist (trim p) (cut p).degree_pos b
      T R κ hT hR hκ _ _ (hRaw p) z z₀ hz hζ₀
  · let F (t : ι) (p : Cut) := finiteWindowMarkedContactAt (G t) H (1+z t) (U t) col lab p
    let F₀ (p : Cut) := finiteWindowMarkedContactAt G₀ H (1+z₀) V col lab p
    let E (p : Cut) := (2 * ENNReal.ofReal ((a^2)⁻¹)) * e p
    have hE : (∑' p, E p) < ⊤ := by
      unfold E
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) he
    have hTerm (p : Cut) : Tendsto (fun t => F t p) l (𝓝 (F₀ p)) := by
      letI (t : ι) : IsFiniteMeasure (raw (G t) (U t) col p).variation := hMoving t p
      letI : IsFiniteMeasure (raw G₀ V col p).variation := hFixed p
      exact nativePositionContactAmplitudeT_cutoff_tendsto_of_etvDist (trim p) (cut p).degree_pos
        (cut p).colors lab T R κ hT hR hκ _ _ (hRaw p) (fun t => 1+z t) (1+z₀)
        (tendsto_const_nhds.add hz) hζ₀
    have hBound : ∀ᶠ t in l, ∀ p, ‖F t p‖ₑ ≤ E p := hPrice.mono fun t ht p =>
      contact_enorm_le_of_rawPrice T κ R a hκ hR ha (G t) (1+z t) ht.1 (U t) col p lab (e p) (ht.2 p)
    have hSum := tendsto_tsum_of_enorm_le_envelope F F₀ E hE.ne hBound hTerm
    have hNorm := (hSum.sub (tendsto_const_nhds (x := ∑' p, F₀ p))).enorm
    rw [sub_self,enorm_zero] at hNorm
    refine hNorm.congr fun t => ?_
    let v := ∑' p, F t p
    let v₀ := ∑' p, F₀ p
    change ‖v-v₀‖ₑ = VectorMeasure.etvDist (VectorMeasure.dirac (0 : Pos (degree (.inr lab)) 1) v)
      (VectorMeasure.dirac 0 v₀)
    have hDirac : VectorMeasure.dirac (0 : Pos (degree (.inr lab)) 1) v - VectorMeasure.dirac 0 v₀ =
        VectorMeasure.dirac 0 (v-v₀) := by
      ext S hS
      by_cases h : (0 : Pos (degree (.inr lab)) 1) ∈ S
      · simp only [sub_apply, VectorMeasure.dirac_apply_of_mem hS h]
      · simp only [sub_apply, VectorMeasure.dirac_apply_of_notMem h, sub_zero]
    rw [VectorMeasure.etvDist, hDirac, VectorMeasure.variation_dirac]
    simp [enorm_eq_nnnorm]

/-- Group the cutoff limit of the one-mark successor on the same
ordered fibres, with the common price on the divided branches and
the restored atoms. -/
theorem exists_cutoffWords_of_pricedCuts
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    (T κ R ρ a : ℝ) (hT : 0 < T) (hκ : 0 < κ) (hR : 0 < R) (hρ : 0 < ρ) (ha : 0 < a)
    (G : ι → NativePositionShellGeometry) (G₀ : NativePositionShellGeometry)
    (U : ι → SelectedPlaneWords) (V : SelectedPlaneWords) (col : Fin 1 → Fin 3)
    (z : ι → ℂ) (z₀ : ℂ) (hz : Tendsto z l (𝓝 z₀)) (hζ₀ : 1+z₀ ≠ 0)
    (e : Cut → ℝ≥0∞) (he : (∑' p, e p) < ⊤)
    (hMoving : ∀ t p, IsFiniteMeasure (raw (G t) (U t) col p).variation)
    (hFixed : ∀ p, IsFiniteMeasure (raw G₀ V col p).variation)
    (hRaw : ∀ p, Tendsto (fun t => VectorMeasure.etvDist (raw (G t) (U t) col p)
      (raw G₀ V col p)) l (𝓝 0))
    (u : ι → ∀ q : SectorWord 1, VM q.1 1) :
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let H := nativePositionTrimGeometryT T R hR
    let A (t : ι) := row (G t) H (1+z t) (U t) col
    let B := row G₀ H (1+z₀) V col
    let signed (Y : ∀ p : Row, VM (degree p) 1) (v : ∀ q : SectorWord 1, VM q.1 1) :=
      ∀ q F, MeasurableSet F → HasSum (fun p : label col ⁻¹' {q} =>
        (cast (congrArg (fun q : SectorWord 1 => VM q.1 1)
          (show label col p.val = q from p.property)) (Y p.val)) F) (v q F)
    (∀ᶠ t in l, ρ * Real.sqrt (‖(1+z t)⁻¹‖/2) ≤ a ∧ ‖(1+z t)⁻¹‖ₑ ≤ 2 ∧
      ∀ p, nativeJetMass T κ a R R ((cut p).directions (inputDirs p)) (raw (G t) (U t) col p) ≤ e p) →
    (∀ᶠ t in l, signed (A t) (u t)) →
    ∃ (v : ∀ q : SectorWord 1, VM q.1 1) (E : SectorWord 1 → ℝ≥0∞),
      (∑' q, E q) < ⊤ ∧ signed B v ∧
      (∀ q, 0 < q.1 → nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) (v q) ≤ E q) ∧
      (∀ᶠ t in l, ∀ q, 0 < q.1 →
        nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) (u t q) ≤ E q) ∧
      ∀ q, 0 < q.1 → Tendsto (fun t => ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*T) κ ((R/2) • x)
        ∂(u t q - v q).variation) l (𝓝 0) := by
  intro H A B signed hPrice hSigned
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  obtain ⟨price,hFin,hCap⟩ := exists_rowPrice_of_rawPrice κ ρ R a hκ hρ hR ha e he
  have hMovingPrice : ∀ᶠ t in l, ∀ p,
      nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ (label col p).2.1) (A t p) ≤ price p :=
    hPrice.mono fun t h => hCap T (G t) (1+z t) (U t) col h.1 h.2.1 h.2.2
  have hLim := row_cutoff_tendsto_of_rawLimits T κ R a hT hκ hR ha G G₀ U V col z z₀ hz hζ₀
    e he hMoving hFixed hRaw (hPrice.mono fun _ h => h.2)
  obtain ⟨v,hv,_,hvMass,huMass,hVar⟩ := finiteWindowPreparedFibre_cutoff_of_rowLimits T κ ρ (R/2)
    hκ.le hρ (half_pos hR) (label col) (fun p => (word p).1.property.2)
    A B u price hFin hSigned hMovingPrice hLim
  exact ⟨v,fun q => ∑' p : label col ⁻¹' {q}, price p.val,
    (ENNReal.tsum_fiberwise price (label col)).trans_lt hFin,hv,hvMass,huMass,hVar⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract.MarkedSuccessor
