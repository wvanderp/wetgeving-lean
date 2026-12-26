import Wetgeving.Europa.Procedureverordening.H03.Duur
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.BeslistermijnTot2026
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Overgangsrecht2026

/-!
# Vreemdelingenwet 2000, art. 43: de beslistermijn voor een asielaanvraag

Bron: BWBR0011823, toestand 17 december 2026. <https://wetten.overheid.nl/BWBR0011823/2026-12-17>

De wet noemt sinds 12 juni 2026 zelf geen beslistermijn voor asiel meer. Art. 42 is vervallen en de termijn staat in art. 35 van de
Procedureverordening, die rechtstreeks werkt. Alleen het uitstel wegens een onzeker land van herkomst heeft nog een artikel, en dat verwijst.
-/

namespace Wetgeving.Vreemdelingenwet2000

open Procedureverordening (Behandeling)

/-- Art. 43: de minister kan het afronden "overeenkomstig artikel 35, zevende lid, van de Procedureverordening" uitstellen. -/
@[artikel "43"]
def art43_uitstelMogelijk (b : Behandeling) (onzekereSituatie tijdelijk geenBesluitTeVerwachten : Bool) : Bool :=
  Procedureverordening.art35_lid7_uitstelMogelijk b onzekereSituatie tijdelijk geenBesluitTeVerwachten

/-- Uitstel wegens een onzeker land van herkomst kan alleen bij een gewone aanvraag. Is de zaak versneld of gaat het om de ontvankelijkheid, dan moet de minister op tijd beslissen, hoe onzeker het
daar ook is. -/
theorem art43_alleenGewoon (b : Behandeling) : art43_uitstelMogelijk b true true true = true ↔ b = .gewoon := by cases b <;> decide

/-- Wat voor de termijn van één asielaanvraag van belang is. -/
structure Asielaanvraag where
  ontvangen : Datum
  /-- Oud recht: Nederland bleek pas op deze dag verantwoordelijk (art. 42 lid 6). -/
  dublinVastgesteld : Option Datum := none
  /-- Oud recht: verlenging volgens art. 42 lid 4 en 5. -/
  verlengingOud : Beslisverlenging := {}
  /-- Nieuw recht: welke behandeling. -/
  behandeling : Behandeling := .gewoon
  /-- Nieuw recht: verlenging in maanden (art. 35 lid 2 en 5 Procedureverordening). -/
  verlengingNieuw : Nat := 0
  deriving DecidableEq, Repr

/-- De uiterste beslisdag zonder uitstel. De dag van de aanvraag kiest het recht: de wet van toen, of de verordening. -/
def Asielaanvraag.uitersteBeslisdag (a : Asielaanvraag) : Dag :=
  if stb2026_127_artIX_lid6_oudeBeslistermijn a.ontvangen.nr then
    (art42_lid1_uitersteBeslisdatum (art42_lid6_begin a.ontvangen a.dublinVastgesteld) a.verlengingOud).nr
  else Procedureverordening.art35_uiterlijk a.behandeling a.ontvangen.nr a.verlengingNieuw

/-- Een aanvraag van vóór 12 juni 2026 houdt de termijn van art. 42 (oud), hoe zij onder het nieuwe recht ook zou worden behandeld. -/
theorem uitersteBeslisdag_oud (a : Asielaanvraag) (b : Behandeling) (n : Nat) (h : a.ontvangen.nr < pactdatum.nr) :
    { a with behandeling := b, verlengingNieuw := n }.uitersteBeslisdag = a.uitersteBeslisdag := by
  simp [Asielaanvraag.uitersteBeslisdag, stb2026_127_artIX_lid6_oudeBeslistermijn, stb2026_127_artIX_lid6_oudRecht, h]

/-- Voor een latere aanvraag doet het oude art. 42 er niet meer toe. -/
theorem uitersteBeslisdag_nieuw (a : Asielaanvraag) (h : pactdatum.nr ≤ a.ontvangen.nr) :
    a.uitersteBeslisdag = Procedureverordening.art35_uiterlijk a.behandeling a.ontvangen.nr a.verlengingNieuw := by
  simp [Asielaanvraag.uitersteBeslisdag, stb2026_127_artIX_lid6_oudeBeslistermijn, stb2026_127_artIX_lid6_oudRecht, Nat.not_lt.2 h]

set_option maxRecDepth 8000 in
/-- **Een kansarme aanvraag moet nu in de helft van de tijd worden afgedaan.** Van 11 juni 2026: zes maanden. Van een dag later en versneld:
drie maanden, en dan zonder mogelijkheid tot verlenging. -/
theorem uitersteBeslisdag_versneld :
    Kalender.datumVan ({ ontvangen := ⟨2026, 6, 11⟩, behandeling := .versneld } : Asielaanvraag).uitersteBeslisdag = ⟨2026, 12, 11⟩ ∧
    Kalender.datumVan ({ ontvangen := ⟨2026, 6, 12⟩, behandeling := .versneld } : Asielaanvraag).uitersteBeslisdag = ⟨2026, 9, 14⟩ := by decide

end Wetgeving.Vreemdelingenwet2000
