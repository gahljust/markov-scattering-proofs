import MarkovScattering.ParticleChargeTreeSourceWardProduct

/-! An explicit network of amputated, minimally coupled Dirac source lines.
Every incident internal or external photon belongs to a specified line.
Momentum conservation at its endpoints and regular proper channels imply
the Ward identities of the whole contraction. -/

namespace MarkovScattering.ParticleChargeTreeNetwork
open ParticleDiracLine ParticleChargeTreeWard
open scoped BigOperators Matrix
noncomputable section

variable {E J V : Type*} [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
variable [Fintype V] [DecidableEq V]

abbrev Port (E J : Type*) := (E × Bool) ⊕ J
abbrev At (host : Port E J → V) (v : V) := {p // host p = v}

def portMomentum (k : E → Momentum) (q : J → Momentum) : Port E J → Momentum
  | .inl (e,false) => k e
  | .inl (e,true) => -k e
  | .inr j => q j

def portWave (x : EdgeAssignment E (Fin 4)) (ε : J → Momentum) : Port E J → Momentum
  | .inl (e,false) => Pi.single (x e).1 1
  | .inl (e,true) => Pi.single (x e).2 1
  | .inr j => ε j

def onLine (host : Port E J → V) (v : V) (k : E → Momentum) (q : J → Momentum)
    (p : At host v) : Momentum := portMomentum k q p.val

def vertex (host : Port E J → V) (v : V) (c : ℂ) (x : EdgeAssignment E (Fin 4))
    (ε : J → Momentum) (p : At host v) : SpinMatrix := c • slash (portWave x ε p.val)

def lineData (host : Port E J → V) (L : V → ParticleSewnLine.Line) (k : E → Momentum)
    (q : J → Momentum) (v : V) : SourceLineData (At host v) :=
  ⟨(L v).mass,(L v).initial,onLine host v k q,(L v).source,(L v).sink⟩

def lineTensor (host : Port E J → V) (L : V → ParticleSewnLine.Line) (k : E → Momentum)
    (q ε : J → Momentum) (v : V) (x : EdgeAssignment E (Fin 4)) : ℂ :=
  (lineData host L k q v).read (vertex host v (L v).charge x ε)

def NetworkRegular (host : Port E J → V) (L : V → ParticleSewnLine.Line)
    (k : E → Momentum) (q : J → Momentum) : Prop :=
  ∀ v (S : Finset (At host v)), S ≠ ∅ → S ≠ Finset.univ →
    virtuality (sourceMomentum (L v).initial (onLine host v k q) S) (L v).mass ≠ 0

def Routed (host : Port E J → V) (L : V → ParticleSewnLine.Line)
    (k : E → Momentum) (q : J → Momentum) : Prop :=
  ∀ v, sourceMomentum (L v).initial (onLine host v k q) Finset.univ = (L v).final

private def directedPair (s : Bool) (i b : Fin 4) := if s then (b,i) else (i,b)

omit [Fintype E] [Fintype J] [DecidableEq J] in
private theorem unvaried (e : E) (s : Bool) (r : {j : E // j ≠ e} → Fin 4 × Fin 4)
    (i b : Fin 4) (ε : J → Momentum) (p : Port E J) (h : p ≠ .inl (e,s)) :
    portWave (fill e r (directedPair s i b)) ε p = portWave (fill e r (b,b)) ε p := by
  cases p with
  | inr j => rfl
  | inl t =>
    obtain ⟨j,t⟩ := t
    by_cases hj : j = e
    · subst j
      cases s <;> cases t <;> simp_all [portWave,directedPair]
    · cases t <;> simp [portWave,fill_other e r _ j hj]

omit [Fintype E] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] in
private theorem other_vertices (host : Port E J → V) (c : ℂ)
    (ε : J → Momentum) (e : E) (s : Bool)
    (r : {j : E // j ≠ e} → Fin 4 × Fin 4) (i b : Fin 4)
    (v : V) (hv : v ≠ host (.inl (e,s))) :
    vertex host v c (fill e r (directedPair s i b)) ε =
      vertex host v c (fill e r (b,b)) ε := by
  funext p
  have h : p.val ≠ .inl (e,s) := fun he => hv (p.property.symm.trans (congrArg host he))
  simp only [vertex, unvaried e s r i b ε p.val h]

omit [Fintype E] [Fintype J] [Fintype V] [DecidableEq V] in
private theorem incident_vertices (host : Port E J → V) (c : ℂ)
    (ε : J → Momentum) (e : E) (s : Bool)
    (r : {j : E // j ≠ e} → Fin 4 × Fin 4) (b : Fin 4) :
    let v := host (.inl (e,s))
    let t : At host v := ⟨.inl (e,s),rfl⟩
    ∃ base : At host v → SpinMatrix, ∀ i, vertex host v c (fill e r (directedPair s i b)) ε =
      Function.update base t (c • slash (Pi.single i 1)) := by
  let v := host (.inl (e,s))
  let t : At host v := ⟨.inl (e,s),rfl⟩
  refine ⟨vertex host v c (fill e r (b,b)) ε,?_⟩
  intro i
  funext p
  change vertex host v c (fill e r (directedPair s i b)) ε p =
    Function.update (vertex host v c (fill e r (b,b)) ε) t (c • slash (Pi.single i 1)) p
  by_cases hp : p = t
  · subst p
    cases s <;> simp [vertex,t,portWave,directedPair]
  · have hne : p.val ≠ .inl (e,s) := fun h => hp (Subtype.ext h)
    simp only [Function.update_of_ne hp,vertex,unvaried e s r i b ε p.val hne]

/-- Each open Lorentz index at every end of every internal photon is
conserved by the actual product of line source inverses. -/
theorem network_Ward (host : Port E J → V) (L : V → ParticleSewnLine.Line)
    (k : E → Momentum) (q ε : J → Momentum) (hs : ∀ v, (L v).OnShell)
    (ht : Routed host L k q) (hr : NetworkRegular host L k q) :
    EndWard k (fun x => ∏ v, lineTensor host L k q ε v x) := by
  let owner := fun e s => host (Sum.inl (e,s))
  let label := fun e s => (⟨Sum.inl (e,s),rfl⟩ : At host (owner e s))
  apply sourced_line_product_endWard k owner label (fun e s => (L (owner e s)).charge)
    (fun _ s => if s then -1 else 1)
    (fun _ s => by cases s <;> norm_num) (lineData host L k q)
    (fun v => ⟨(hs v).1,ht v ▸ (hs v).2,hr v⟩)
    (by intro e s; cases s <;> simp [lineData,onLine,portMomentum,label])
    (fun v x => vertex host v (L v).charge x ε)
  · intro e r i b v hv
    exact other_vertices host _ ε e false r i b v hv
  · intro e r a i v hv
    exact other_vertices host _ ε e true r i a v hv
  · exact fun e r b => incident_vertices host _ ε e false r b
  · exact fun e r a => incident_vertices host _ ε e true r a

theorem network_gauge_independent (host : Port E J → V) (L : V → ParticleSewnLine.Line)
    (k : E → Momentum) (q ε : J → Momentum) (hs : ∀ v, (L v).OnShell)
    (ht : Routed host L k q) (hr : NetworkRegular host L k q)
    (D : Propagators E (Fin 4)) (a b : E → Momentum) :
    contract (fun e i j => D e i j+k e i*b e j+a e i*k e j)
        (fun x => ∏ v, lineTensor host L k q ε v x) =
      contract D (fun x => ∏ v, lineTensor host L k q ε v x) :=
  contract_gauge_independent k _ (network_Ward host L k q ε hs ht hr) D a b

/-- An external polarization replaced by its own momentum kills the
network with arbitrary propagators and all other waves held fixed. -/
theorem network_external_Ward (host : Port E J → V) (L : V → ParticleSewnLine.Line)
    (k : E → Momentum) (q ε : J → Momentum) (hs : ∀ v, (L v).OnShell)
    (ht : Routed host L k q) (hr : NetworkRegular host L k q) (j : J)
    (D : Propagators E (Fin 4)) :
    contract D (fun x => ∏ v, lineTensor host L k q (Function.update ε j (q j)) v x) = 0 := by
  unfold contract
  apply Finset.sum_eq_zero
  intro x _
  let v := host (.inr j)
  let t : At host v := ⟨.inr j,rfl⟩
  have hz : lineTensor host L k q (Function.update ε j (q j)) v x = 0 := by
    simp only [lineTensor,SourceLineData.read,lineData]
    apply sourcedLine_ward_any t _ (L v).charge
    · simp [vertex,portWave,portMomentum,onLine,t]
    · exact (hs v).1
    · rw [ht v]; exact (hs v).2
    · exact hr v
  apply mul_eq_zero_of_left
  exact Finset.prod_eq_zero (Finset.mem_univ v) hz

end
end MarkovScattering.ParticleChargeTreeNetwork
