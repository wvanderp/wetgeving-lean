import Wetgeving.Rijk.Gemeentewet.H06.Vergoedingen
import Wetgeving.Rijk.Provinciewet.H05.Commissies

/-!
# Provinciewet, hoofdstuk VI: geldelijke voorzieningen voor staten- en commissieleden (art. 93–96)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>
-/

namespace Wetgeving.Provinciewet

/-- Waarvoor een vergoeding is. -/
@[artikel "93" 1, artikel "94" 1, artikel "94" 2]
inductive Vergoeding where
  /-- Art. 93 lid 1 en 94 lid 2: voor het werk. -/
  | werk
  /-- Art. 93 lid 1: een tegemoetkoming in de kosten. -/
  | kosten
  /-- Art. 94 lid 1 onder a: per bijgewoonde commissievergadering. -/
  | vergadering
  /-- Art. 94 lid 1 onder b: reis- en verblijfskosten. -/
  | reisEnVerblijf
  deriving DecidableEq, Repr

/-- Art. 93 lid 1 en 3 en 94 lid 1 en 2: de vergoeding waarop recht bestaat. Een commissielid dat ook in provinciale of gedeputeerde staten zit, krijgt niets extra. `vasteVergoeding`: provinciale staten gaven het
dagelijks bestuur van de commissie in een bijzonder geval een vaste vergoeding. Die is alleen voor het werk: een tegemoetkoming in de kosten, die art. 96 lid 2 Gemeentewet wel noemt, staat er niet bij. -/
@[artikel "93" 1, artikel "93" 3, artikel "94" 1, artikel "94" 2]
def recht (vasteVergoeding : Bool) : Gemeentewet.Vergoedingsgerechtigde → List Vergoeding
  | .raadslid | .raadslidMetVerlof => [.werk, .kosten]
  | .raadslidTevensWethouder | .commissielid true => []
  | .commissielid false => [.vergadering, .reisEnVerblijf] ++ if vasteVergoeding then [.werk] else []

vereist Kieswet art "X 10" voor recht omdat "tijdelijk ontslag wegens zwangerschap, bevalling of ziekte"

/-- De vergoeding van de Gemeentewet, gesplitst in de delen die de Provinciewet noemt. -/
@[artikel "93" 1, artikel "94" 1]
def vanGemeentewet : Gemeentewet.Vergoeding → List Vergoeding
  | .werkEnKosten => [.werk, .kosten]
  | .vergaderingEnReis => [.vergadering, .reisEnVerblijf]

/-- **Een vaste vergoeding dekt bij de provincie niet de onkosten, bij de gemeente wel.** Verder hebben staten- en raadsleden op hetzelfde recht. -/
theorem recht_naastGemeentewet (g : Gemeentewet.Vergoedingsgerechtigde) : recht false g = (Gemeentewet.Vergoedingsgerechtigde.recht false g).flatMap vanGemeentewet ∧
    recht true (.commissielid false) = [.vergadering, .reisEnVerblijf, .werk] ∧
    ((Gemeentewet.Vergoedingsgerechtigde.commissielid false).recht true).flatMap vanGemeentewet = [.vergadering, .reisEnVerblijf, .werk, .kosten] := by
  refine ⟨?_, by decide, by decide⟩
  cases g with
  | commissielid b => cases b <;> decide
  | _ => decide

/-- Art. 93 lid 2 en 4: de regeling van bijzondere kosten en voorzieningen, en die van lid 1, is een verordening die de AMvB volgt. -/
@[artikel "93" 2, artikel "93" 4]
def art93_verordeningGeldig (bijVerordening volgensAmvb : Bool) : Bool := bijVerordening && volgensAmvb

/-- Art. 94 lid 3: over de vergoeding per vergadering moeten er bij of krachtens AMvB regels zijn, over de overige kan het. -/
@[artikel "94" 3]
def art94_lid3_grondslag (v : Vergoeding) : Grondwet.Opdracht := ⟨.bijOfKrachtens, v == .vergadering⟩

/-- Reiskosten vallen onder "de overige vergoedingen": daarover hoeven er geen regels te zijn. -/
theorem art94_lid3_verplicht (v : Vergoeding) : (art94_lid3_grondslag v).nageleefd none = (v != .vergadering) ∧ (art94_lid3_grondslag v).nageleefd (some .krachtensWet) = true := by cases v <;> decide

/-- Aan wie een verordening over vergoedingen gaat, en wie ander voordeel goedkeurt: de minister van BZK (art. 95 en 96 lid 2). Bij gemeenten zijn dat gedeputeerde staten. -/
@[artikel "95", artikel "96" 2]
def vergoedingsverordeningNaar (artikel : String) : Option Minister := if artikel ∈ ["93", "94", "96"] then some .onzeMinister else none

/-- Elke verordening die geld aan statenleden of commissieleden geeft, komt langs de minister. -/
theorem vergoedingsverordening_alle : ["93", "94", "96"].map vergoedingsverordeningNaar = [some .onzeMinister, some .onzeMinister, some .onzeMinister] ∧ vergoedingsverordeningNaar "79k" = none := by decide

/-- Art. 96: mag een staten- of commissielid dit ten laste van de provincie krijgen? Andere vergoedingen dan de wettelijke niet; andere voordelen als de wet of een verordening ze toekent, en de verordening pas na
goedkeuring door de minister (`goedgekeurdDoorGS` is hier de goedkeuring door de minister). -/
@[artikel "96" 1, artikel "96" 2]
def art96_toegestaan : Gemeentewet.Art99_Voordeel → Bool
  | .vergoeding krachtensWet => krachtensWet
  | .anderVoordeel krachtensWet bijVerordening goedgekeurd => krachtensWet || (bijVerordening && Awb.art10_25_kanInWerkingTreden true goedgekeurd)

end Wetgeving.Provinciewet
