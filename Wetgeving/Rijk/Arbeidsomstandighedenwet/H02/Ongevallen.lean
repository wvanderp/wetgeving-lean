import Wetgeving.Rijk.Arbeidsomstandighedenwet.H01.Begrippen

/-!
# Arbeidsomstandighedenwet, art. 9: melden van ongevallen en beroepsziekten

Bron: BWBR0010346, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0010346/2026-07-01>
-/

namespace Wetgeving.Arbeidsomstandighedenwet

/-- Een ongeval met zijn gevolgen (art. 9 lid 1 en 2). -/
@[artikel "9" 1, artikel "9" 2]
structure Ongeval where
  gebeurtenis : Gebeurtenis
  blijvendLetsel : Bool := false
  ziekenhuisopname : Bool := false
  /-- Het verzuim, in werkdagen. -/
  verzuim : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 9 lid 1: de werkgever meldt het ongeval direct aan de toezichthouder. -/
@[artikel "9" 1]
def Ongeval.melden (o : Ongeval) : Bool := o.gebeurtenis.arbeidsongeval && (o.gebeurtenis.dood || o.blijvendLetsel || o.ziekenhuisopname)

/-- Art. 9 lid 2: het ongeval komt met aard en datum op de lijst: elk gemeld ongeval, en elk ongeval met "meer dan drie werkdagen" verzuim. -/
@[artikel "9" 2]
def Ongeval.opLijst (o : Ongeval) : Bool := o.melden || (o.gebeurtenis.arbeidsongeval && decide (3 < o.verzuim))

/-- **Een week thuis met een verstuikte enkel hoeft niet te worden gemeld, maar wel opgeschreven.** Bij drie dagen hoeft geen van beide. -/
theorem enkel_nietMelden (n : Nat) : let o : Ongeval := { gebeurtenis := ⟨true, true, true, false⟩, verzuim := n }
    o.melden = false ∧ (o.opLijst = true ↔ 4 ≤ n) := by
  simp [Ongeval.melden, Ongeval.opLijst, Gebeurtenis.arbeidsongeval]; omega

/-- Eén nacht ziekenhuis is altijd een melding waard, ook zonder verdere dagen verzuim, en wat is gemeld staat op de lijst. -/
theorem ziekenhuis_melden (o : Ongeval) (h : o.gebeurtenis.arbeidsongeval = true) (hz : o.ziekenhuisopname = true) : o.melden = true ∧ o.opLijst = true := by
  simp [Ongeval.melden, Ongeval.opLijst, h, hz]

/-- **Een vrijwilliger die van de ladder valt, telt niet.** Zonder werknemer is er geen arbeidsongeval, hoe ernstig het letsel ook is. -/
theorem vrijwilliger_geenMelding (o : Ongeval) (p : Onbetaalde) (hp : p.vrijwilliger = true) (h : o.gebeurtenis.werknemerDoorArbeid = p.werknemer) :
    o.melden = false := by
  have : p.werknemer = false := by simp [Onbetaalde.werknemer, art1_werknemer, hp]
  simp [Ongeval.melden, Gebeurtenis.arbeidsongeval, h, this]

/-- Aan wie iets wordt gemeld (art. 9 lid 1 en 3). -/
@[artikel "9" 1, artikel "9" 3]
inductive Meldpunt where
  | toezichthouder
  /-- De instelling die Onze Minister aanwijst; hij betaalt haar kosten (lid 4). -/
  | instellingBeroepsziekten
  deriving DecidableEq, Repr

/-- Wie iets meldt (art. 9 lid 1 en 3). -/
@[artikel "9" 1, artikel "9" 3]
inductive Melder where
  | werkgever
  /-- De bedrijfsarts die zieken begeleidt (art. 14 lid 1 onder b), of de arbodienst. -/
  | bedrijfsartsOfArbodienst
  deriving DecidableEq, Repr

/-- Wat er wordt gemeld. -/
@[artikel "9" 1, artikel "9" 3]
inductive Meldingssoort where
  | ernstigOngeval | beroepsziekte
  deriving DecidableEq, Repr

/-- Art. 9 lid 1 en 3: wie meldt wat, en waar. -/
@[artikel "9" 1, artikel "9" 3]
def Meldingssoort.route : Meldingssoort → Melder × Meldpunt
  | .ernstigOngeval => (.werkgever, .toezichthouder)
  | .beroepsziekte => (.bedrijfsartsOfArbodienst, .instellingBeroepsziekten)

/-- **Een beroepsziekte komt niet bij de toezichthouder terecht**, en de werkgever is niet de melder. -/
theorem beroepsziekte_route (m : Meldingssoort) : m.route.2 = .toezichthouder ↔ m.route.1 = .werkgever := by cases m <;> decide

/-- Art. 9 lid 5: de werkgever mag gegevens over gezondheid verwerken als dat nodig is om een ernstig ongeval te melden. Lid 2, de lijst, noemt lid 5 niet. -/
@[artikel "9" 5]
def art9_lid5_gezondheidVerwerken (voorMelding noodzakelijk geheimhouding : Bool) : Bool := voorMelding && noodzakelijk && geheimhouding

vereist AVG art "9" lid 2 voor art9_lid5_gezondheidVerwerken omdat "art. 9 lid 5: de uitzondering op het verbod, onder b"
vereist UitvoeringswetAVG art "30" lid 4 voor art9_lid5_gezondheidVerwerken omdat "art. 9 lid 5: alleen wie tot geheimhouding verplicht is"

/-- **Voor de eigen lijst krijgt de werkgever geen vrijbrief om medische gegevens te bewaren.** De uitzondering geldt voor "het eerste lid"; op de lijst staan alleen aard en datum. -/
theorem lijst_geenMedischeGegevens (n g : Bool) : art9_lid5_gezondheidVerwerken false n g = false := rfl

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Dood, blijvend letsel en opname zijn elk apart genoeg voor een melding. -/
theorem melden_elkeGrond (d b z : Bool) (v : Nat) : (Ongeval.mk ⟨true, true, true, d⟩ b z v).melden = (d || b || z) := by cases d <;> cases b <;> cases z <;> rfl

/-- Medische gegevens bij een melding: alleen als het nodig is en onder geheimhouding. -/
theorem gezondheid_elkeEis (n g : Bool) : art9_lid5_gezondheidVerwerken true n g = (n && g) := by cases n <;> cases g <;> rfl

end Wetgeving.Arbeidsomstandighedenwet
