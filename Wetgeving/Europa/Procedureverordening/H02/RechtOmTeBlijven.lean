import Basis.Verwijzing

/-!
# Procedureverordening, art. 10 en 56: mag de verzoeker blijven tot er is beslist?

Bron: Verordening (EU) 2024/1348, geconsolideerde tekst van 27 februari 2026 (CELEX 02024R1348-20260227).

Lid 3 sluit het recht zelf uit. Lid 4 laat de keuze aan de lidstaat. Nederland heeft alle uitzonderingen gemaakt: art. 8 onder f 2° van de
Vreemdelingenwet 2000 verwijst naar lid 3 en 4.
-/

namespace Wetgeving.Procedureverordening

/-- Aan wie een verzoeker wordt uitgeleverd of overgeleverd (lid 4 onder b). -/
@[artikel "10" 4]
inductive Bestemming where
  | lidstaat
  | derdeLand
  | internationaalGerecht
  deriving DecidableEq, Repr

/-- Art. 56: wanneer bij een volgend verzoek een uitzondering kan. -/
@[artikel "56"]
inductive VolgendVerzoek where
  /-- Dit is het eerste verzoek. -/
  | geen
  /-- Een volgend verzoek waarvoor art. 56 niets regelt. -/
  | ander
  /-- a: een eerste volgend verzoek. `louterVertraging`: alleen om vertrek te vertragen of verhinderen. `nietVerderBehandeld`: niet-ontvankelijk
  volgens art. 55 lid 7. -/
  | eerste (louterVertraging nietVerderBehandeld : Bool)
  /-- b: een tweede of later volgend verzoek, na een definitieve afwijzing van een eerder volgend verzoek. -/
  | naDefinitieveAfwijzing
  deriving DecidableEq, Repr

/-- De feiten waar art. 10 naar vraagt. -/
@[artikel "10"]
structure Verzoekersituatie where
  /-- Lid 3: overlevering aan een andere lidstaat op grond van een Europees aanhoudingsbevel. -/
  europeesAanhoudingsbevel : Bool := false
  /-- Lid 4 onder a. -/
  volgendVerzoek : VolgendVerzoek := .geen
  /-- Lid 4 onder b: uitlevering of overlevering voor vervolging of straf. -/
  uitlevering : Option Bestemming := none
  /-- Lid 4 onder c: gevaar voor de openbare orde of de nationale veiligheid (oordeel). -/
  gevaar : Bool := false
  /-- Verwijdering zou direct of indirect tot refoulement leiden (oordeel). -/
  refoulement : Bool := false
  deriving DecidableEq, Repr

/-- Art. 56, "onverminderd het beginsel van non-refoulement". -/
@[artikel "56"]
def art56_uitzondering (v : VolgendVerzoek) (refoulement : Bool) : Bool :=
  !refoulement && match v with
    | .geen | .ander => false
    | .eerste louterVertraging nietVerderBehandeld => louterVertraging && nietVerderBehandeld
    | .naDefinitieveAfwijzing => true

/-- Art. 10 lid 5: aan een derde land of een internationaal gerecht mag alleen als dat niet tot refoulement leidt. -/
@[artikel "10" 5]
def art10_lid5_uitleveringMag (b : Bestemming) (refoulement : Bool) : Bool := b == .lidstaat || !refoulement

/-- Art. 10 lid 4: een lidstaat kan voor deze verzoeker een uitzondering maken. -/
@[artikel "10" 4]
def art10_lid4_uitzonderingKan (s : Verzoekersituatie) : Bool :=
  art56_uitzondering s.volgendVerzoek s.refoulement || s.uitlevering.any (art10_lid5_uitleveringMag · s.refoulement) ||
    (s.gevaar && !s.refoulement)

/-- Art. 10 lid 1, 3 en 4: de verzoeker mag blijven tot de beslissingsautoriteit heeft beslist. `uitzonderingenIngevoerd`: de lidstaat maakt
gebruik van lid 4. -/
@[artikel "10" 1, artikel "10" 3]
def art10_magBlijven (uitzonderingenIngevoerd : Bool) (s : Verzoekersituatie) : Bool :=
  !s.europeesAanhoudingsbevel && !(uitzonderingenIngevoerd && art10_lid4_uitzonderingKan s)

/-- Wie voor het eerst asiel vraagt en niet wordt overgeleverd of als gevaar geldt, mag altijd blijven. -/
theorem art10_eersteVerzoek (u : Bool) : art10_magBlijven u {} = true := by cases u <;> rfl

/-- **Bij dreigend refoulement blijft alleen de overlevering binnen de Unie over.** Een volgend verzoek, een gevaar voor de openbare orde
of uitlevering aan een derde land nemen het recht om te blijven dan niet weg. -/
theorem art10_refoulement (s : Verzoekersituatie) (u : Bool) (h : s.refoulement = true) (hb : s.europeesAanhoudingsbevel = false)
    (hu : s.uitlevering ≠ some .lidstaat) : art10_magBlijven u s = true := by
  obtain ⟨b, v, x, g, r⟩ := s
  simp only at h hb hu
  subst h hb
  cases x with
  | none => simp [art10_magBlijven, art10_lid4_uitzonderingKan, art56_uitzondering]
  | some x => cases x <;> simp_all [art10_magBlijven, art10_lid4_uitzonderingKan, art56_uitzondering, art10_lid5_uitleveringMag]

end Wetgeving.Procedureverordening
