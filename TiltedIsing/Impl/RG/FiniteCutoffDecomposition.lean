-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TestedScalarBoundsAtR
public import TiltedIsing.Impl.RG.SourceTransportComparisonR
public import TiltedIsing.Impl.RG.ScalarMarkedCard
public import TiltedIsing.Impl.RG.SmoothSourceJointCumulants
public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomicOn
public import TiltedIsing.Impl.RG.AtomicNativeBulkResponseOn
public import TiltedIsing.Impl.RG.AnnularFiniteCutoffAssembly
import TiltedIsing.Impl.RG.SmoothSourceCumulants
import Mathlib.Tactic

@[expose] public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

variable {ν : StationaryErgodicLozengeLaw}
  (B : CoefficientRgBulkSourceResponseData ν) (D : AdaptedInfraredCutoffData)
  (u : ℝ) (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
  (T : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (hT : ∀ i, (T i).det ≠ 0)
  (c : Fin 3 → Bool → ℂ) (g : ℂ)

/-- Component (a): the full sampled lattice telescope, including its analytic and
Taylor-pairing summability clauses. -/
def Packet9LatticeTestedTelescope : Prop :=
  (∀ E, AnalyticAt ℂ (B.sourceFunctional E).ultraviolet 0 ∧
    ∀ j, AnalyticAt ℂ ((B.sourceFunctional E).scaleTerm j) 0) ∧
  ∀ m : ℕ, 3 ≤ m → ∀ ε R S (a : Fin m → EdgeSourceProfiles),
    Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+,
    let A := packet9LatticeProfiles a k
    let U := fun E => (B.sourceFunctional E).ultraviolet
    let L := fun j E => (B.sourceFunctional E).scaleTerm j
    Packet9TaylorPairingSummable U A ∧ (∀ j, Packet9TaylorPairingSummable (L j) A) ∧
    HasSum (fun j => packet9TaylorPairing (L j) A)
      ((∑' e : Fin m → CoefficientRgEdge,
        (∏ i, A i (e i)) * (coefficientRgEdgeCumulant ν m e : ℂ)) - packet9TaylorPairing U A)

/-- Component (b): the actual adapted reference cutoff tends, in the required nested order,
to the signed plane-shell total. The real native coupling `u` and complex cutoff coupling `g`
remain separate inputs. -/
def Packet9ReferenceTestedTelescope : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ ε R S, ∃ k₁ : ℕ+, ∀ a : Fin m → EdgeSourceProfiles,
    ∀ ha : Packet10UniformAnnularEdgeProfiles ε R S a, ∀ k : ℕ+, k₁ ≤ k →
    let Jp := fun i ω => packet9TransportedSourceR c (a i) k ω
    Packet9ScalarUVGerm D u Jp ∧
    (∀ᶠ L : ℝ in atTop, ∀ᶠ t in 𝓝 0, Tendsto
      (fun N => packet9UVScalarFunN D u Jp L N t) atTop (𝓝 (packet9UVScalarFun D u Jp L t))) ∧
    ((∀ᶠ L : ℝ in atTop, AnalyticAt ℂ (packet9UVScalarFun D u Jp L) 0) ∧
      ∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
        AnalyticAt ℂ (packet9ShellScalarFun D u Jp j L) 0) ∧
    Packet9PlaneUVLimit D u Jp ∧
    Packet9PlaneShellLimits D u Jp ∧
    ∃ z : ℂ, HasSum (packet9PlaneShell D u Jp) (z - packet9PlaneUVScalar D u Jp) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ i : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        dist (referenceLatticeHigherAnnularCutoff P χ (T i) (hT i)
          (fun j ω => packet9TransportedSource c (a j) k ω)
          (fun j ω => packet9_transportedSource_fourier_hasCompactSupport ha c k j ω) N g) z < η

/-- Component (c) is exactly the all-order tested scalar bounds at the reflected
height-to-native chart; it is not an order-two slice. -/
def Packet9TestedMajorant : Prop := Packet9TestedScalarBoundsAtR B D u c

private theorem packet9_tested_sum_bound {x z U V : ℂ} {m J : ℕ} {C K d : ℝ}
    (hm : 3 ≤ m) (hK : 1 ≤ K) (hd : 0 < d) (hC : 0 ≤ C)
    (hJ : K * d < (2 : ℝ) ^ (J + 1)) (Δ : ℕ → ℂ)
    (hs : HasSum Δ ((x - U) - (z - V)))
    (hU : ‖U‖ ≤ C * K ^ (2 - (m : ℝ))) (hV : ‖V‖ ≤ C * K ^ (2 - (m : ℝ)))
    (hl : ∑ j ∈ Finset.range J, ‖Δ j‖ ≤ C * K ^ (-(1 / 128 : ℝ)))
    (hh : ∀ l : ℕ, ‖Δ (J + l)‖ ≤
      C * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) * (2 : ℝ) ^ (-(l : ℝ) / 4)) :
    dist x z ≤ (3 * C + C * (d / 2) ^ (-(1 / 128 : ℝ)) *
      (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹) * K ^ (-(1 / 128 : ℝ)) := by
  let b : ℝ := -(1 / 128 : ℝ)
  let q : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h0 : 0 ≤ q := by unfold q; positivity
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hc := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hK (show 2 - (m : ℝ) ≤ b by
      unfold b
      linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm])) hC
  have hj : (2 : ℝ) ^ (b * J) ≤ (d / 2) ^ b * K ^ b := by
    rw [mul_comm b, Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.mul_rpow (by positivity) hk.le]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by unfold b; norm_num)
    rw [pow_succ] at hJ
    linarith
  have ht : ‖∑' l : ℕ, Δ (l + J)‖ ≤ C * (d / 2) ^ b * (1 - q)⁻¹ * K ^ b := by
    have htail : ∀ l : ℕ, ‖Δ (l + J)‖ ≤ C * (2 : ℝ) ^ (b * J) * q ^ l := by
      intro l
      rw [Nat.add_comm l, show q ^ l = (2 : ℝ) ^ (-(l : ℝ) / 4) by
        unfold q
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring]
      exact hh l
    refine (smoothSourceIntegratedTail_of_shellBound (fun l => Δ (l + J)) _ h0 hq htail).2.trans ?_
    rw [show C * (d / 2) ^ b * (1 - q)⁻¹ * K ^ b =
        C * ((d / 2) ^ b * K ^ b) * (1 - q)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hC)
      (inv_nonneg.mpr (sub_nonneg.mpr hq.le))
  have he : x - z = (U - V) + ((∑ j ∈ Finset.range J, Δ j) + ∑' l, Δ (l + J)) := by
    rw [hs.summable.sum_add_tsum_nat_add, hs.tsum_eq]
    abel
  rw [dist_eq_norm, he]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hU.trans hc) (hV.trans hc)))
    ((norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans hl) ht))).trans ?_)
  unfold b q
  exact le_of_eq (by ring)

/-- The accepted finite-cutoff combinator. Its three inputs are precisely the lattice
telescope, reference telescope, and independent all-order tested majorant. -/
theorem packet9FiniteCutoffSignedDensity_of_testedComponents
    (h : Packet9LatticeTestedTelescope B ∧
      Packet9ReferenceTestedTelescope D u P χ T hT c g ∧
      Packet9TestedMajorant B D u c) :
    Packet9FiniteCutoffSignedDensity ν B P χ T hT c g := by
  intro m hm ε R S
  obtain ⟨hA, hB, hC⟩ := h
  obtain ⟨k₀, C, hC0, hc⟩ := hC m hm ε R S
  obtain ⟨k₁, hb⟩ := hB m hm ε R S
  let d := D.shell.dStar.val
  have hd : 0 < d := D.shell.dStar.property
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
  let k₂ : ℕ+ := ⟨n, by exact_mod_cast (show (0 : ℝ) < n from lt_trans (by positivity) hn)⟩
  let q : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hq : 0 < 1 - q := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  let M := 3 * C + C * (d / 2) ^ (-(1 / 128 : ℝ)) * (1 - q)⁻¹
  refine ⟨max k₀ (max k₁ k₂), M + 2, by unfold M; positivity, ?_⟩
  intro a ha k hk
  obtain ⟨hk₀, hk'⟩ := max_le_iff.mp hk
  obtain ⟨hk₁, hk₂⟩ := max_le_iff.mp hk'
  let K := ((k : ℕ) : ℝ)
  have hK : 1 ≤ K := by
    unfold K
    exact_mod_cast (show 1 ≤ (k : ℕ) from k.pos)
  have hKd : 1 ≤ K * d := by
    apply (div_le_iff₀ hd).mp
    exact hn.le.trans (Nat.cast_le.mpr (show n ≤ (k : ℕ) from hk₂))
  obtain ⟨J, hj, hJ⟩ := exists_nat_pow_near hKd (by norm_num : (1 : ℝ) < 2)
  have h1 : 1 ≤ K * infraredScale D.shell J := by
    rw [infraredScale, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    exact hj
  have h2 : K * infraredScale D.shell J < 2 := by
    rw [infraredScale, ← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm (2 : ℝ)]
    rwa [pow_succ] at hJ
  obtain ⟨_, _, hU, hV, _, hlo, hhi⟩ := hc a ha k hk₀ J h1 h2
  obtain ⟨_, _, hl⟩ := hA.2 m hm ε R S a ha k
  obtain ⟨_, _, _, _, _, z, hp, hz⟩ := hb a ha k hk₁
  let A := packet9LatticeProfiles a k
  let x := ∑' e : Fin m → CoefficientRgEdge,
    (∏ i, A i (e i)) * (coefficientRgEdgeCumulant ν m e : ℂ)
  let η := K ^ (-(1 / 128 : ℝ))
  have hη : 0 < η := Real.rpow_pos_of_pos (zero_lt_one.trans_le hK) _
  have hx : dist x z ≤ M * η :=
    packet9_tested_sum_bound hm hK hd hC0 hJ _ (hl.sub hp) hU hV hlo hhi
  have hf := smoothSource_jointDerivative_tendsto_weightedEdgeCumulant B
    (show 2 ≤ m by omega) A (fun j => packet9_latticeProfile_summable (a j) k)
  filter_upwards [hz η hη] with i hi
  filter_upwards [hi] with N hN
  filter_upwards [Metric.tendsto_nhds.mp hf η hη] with F hF
  rw [← dist_eq_norm]
  refine (dist_triangle4 _ x z _).trans ?_
  rw [dist_comm z]
  exact (add_le_add (add_le_add hF.le hx) hN.le).trans
    (show η + M * η + η ≤ (M + 2) * η by linarith)

/-- The selected-law annular assembly with the three finite-cutoff components exposed.
The reference data and the real native coupling are named alongside the complex cutoff
comparison, so the majorant is available independently of the conclusion it proves. -/
theorem packet10AtomicAnnularOn_of_selectedLawTestedComponents
    (I : ∀ F : Family, ∀ hF : Admissible F,
      Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hComponents : ∀ F hF, Packet8AtomicEventuallyOn (I F hF)
      (fun A _ =>
        let ν := ((I F hF).pressureChart _ A.stopped _ _ _ _).data.law
          A.point.val A.point.property
        ∃ (B₀ : HmsosCanonicalAnalyticBulkResponse)
          (hUV : ∀ E, (B₀.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E))
          (hShell : ∀ E j,
            (B₀.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j),
          ∃ (G : GMT20WardTorusParameters) (w δ : ℝ) (χ : ReferenceLatticeProfile)
            (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
            (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (V₀ : ℝ),
            ReferenceLatticeWardHasGaussianWidth G w ∧ 0 < δ ∧ δ ≤ w ∧
            IsCompact K ∧ (∀ S ∈ K, referenceLatticeVolume S = 1) ∧
            S₀ ∈ K ∧ 1 ≤ V₀ ∧
            ∃ hB₀ : (Real.sqrt V₀ • S₀).det ≠ 0,
              ∃ (D : AdaptedInfraredCutoffData) (u : ℝ),
                ∀ (c : Fin 3 → Bool → ℂ) (g : ℂ),
                  let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShell
                  Packet9LatticeTestedTelescope B ∧
                  Packet9ReferenceTestedTelescope D u G χ
                    (fun _ : ℕ => Real.sqrt V₀ • S₀) (fun _ => hB₀) c g ∧
                  Packet9TestedMajorant B D u c)) :
    Packet10AtomicAnnularOn I := by
  intro F hF
  let P := I F hF
  obtain ⟨βC, hβC⟩ := Filter.eventually_atTop.1 (hComponents F hF)
  let β₉ := max βC (packet8_stoppedReference_of_packet5On P).base
  have hβC₉ : βC ≤ β₉ := le_max_left _ _
  have hbase : (packet8_stoppedReference_of_packet5On P).base ≤ β₉ := le_max_right _ _
  refine ⟨β₉, ?_⟩
  change ∀ β (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF
      P.toPacket10SectorLawStoppedProducerInputsOn β₉).threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
    let ν := ((packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF
      P.toPacket10SectorLawStoppedProducerInputsOn β₉).select β hβ hb x y hx).val
    ∃ B : CoefficientRgBulkSourceResponseData ν, Packet9AnnularLargeScaleComparisonInput ν B
  have hComponentsAt := hβC β₉ hβC₉ hbase
  intro β hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₉ hβ hb hx
  let ν := ((P.pressureChart β A.stopped hb x y hx).data.law A.point.val A.point.property)
  obtain ⟨B₀, hUV, hShell, G, w, δ, χ, K, S₀, V₀, hG, hδ, hw, hK, hvol,
      hS₀, hV₀, hB₀, D, u, hThree⟩ := hComponentsAt β hβ hb x y hx
  let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShell
  have hFinite' : ∀ (c : Fin 3 → Bool → ℂ) (g : ℂ),
      Packet9FiniteCutoffSignedDensity ν B G χ
        (fun _ : ℕ => Real.sqrt V₀ • S₀) (fun _ => hB₀) c g := by
    intro c g
    have hThree' :
        Packet9LatticeTestedTelescope B ∧
          Packet9ReferenceTestedTelescope D u G χ
            (fun _ : ℕ => Real.sqrt V₀ • S₀) (fun _ => hB₀) c g ∧
          Packet9TestedMajorant B D u c := by
      simpa [B, ν, A, P] using hThree c g
    exact packet9FiniteCutoffSignedDensity_of_testedComponents
      B D u G χ (fun _ : ℕ => Real.sqrt V₀ • S₀) (fun _ => hB₀) c g hThree'
  have hLarge := packet9_largeScaleComparison_of_namedFiniteCutoffFields ν B G
    hG hδ hw χ K hK hvol S₀ hS₀ V₀ hV₀ hB₀ hFinite'
  exact ⟨B, hLarge⟩

#print Packet9LatticeTestedTelescope
#print Packet9ReferenceTestedTelescope
#print Packet9TestedMajorant
#print Packet9FiniteCutoffSignedDensity
#print packet9FiniteCutoffSignedDensity_of_testedComponents
#print Packet10AtomicAnnularOn
#print packet10AtomicAnnularOn_of_selectedLawTestedComponents

end TiltedIsing.Impl.RG.Weak51
