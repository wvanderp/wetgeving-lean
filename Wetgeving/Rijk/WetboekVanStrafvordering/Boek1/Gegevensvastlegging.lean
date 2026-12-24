import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Beslag
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Ontoegankelijkmaking

/-!
# Wetboek van Strafvordering, Boek 1, titel IV, vierde tot en met negende afdeling

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.

Orde bij ambtsverrichtingen (art. 124), schouw en doorzoeking (art. 125), doorzoeking ter vastlegging van gegevens (art. 125i–125n) en
het strafrechtelijk financieel onderzoek (art. 126–126fa). De zesde afdeling is leeg; een achtste is er niet.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-! ## Art. 124 en 125 -/

/-- Wat de leider van een ambtsverrichting kan doen met wie de orde verstoort (art. 124 lid 3). -/
@[artikel "124" 3]
inductive Ordemaatregel where
  | waarschuwing | bevelTotVertrek
  /-- Verwijderen, en in verzekering houden tot het einde van de verrichting. -/
  | verwijderenEnVasthouden
  deriving DecidableEq, Repr

/-- Art. 124: is deze maatregel mogelijk? Verwijderen en vasthouden pas na weigering. De leiding heeft de voorzitter, rechter of ambtenaar
(lid 1); parketpolitie en aangewezen functionarissen volgen zijn aanwijzingen (lid 5); een proces-verbaal gaat in het dossier
(lid 4). -/
@[artikel "124" 1, artikel "124" 2, artikel "124" 3, artikel "124" 4, artikel "124" 5]
def Ordemaatregel.mogelijk (verstoort weigert : Bool) : Ordemaatregel → Bool
  | .waarschuwing | .bevelTotVertrek => verstoort
  | .verwijderenEnVasthouden => verstoort && weigert

/-- Art. 125: bij een schouw of doorzoeking: bewaken, afsluiten, en verbieden weg te gaan of te telefoneren tot het einde. Wie dat overtreedt,
kan tot het einde worden vastgehouden. -/
@[artikel "125" 1, artikel "125" 2]
def art125_vasthouden (onderzoekLoopt overtreedtBevel bewilliging : Bool) : Bool := onderzoekLoopt && overtreedtBevel && !bewilliging

/-! ## Art. 125i–125n: doorzoeken om gegevens vast te leggen -/

/-- Art. 125i: dezelfde bevoegdheden als bij een doorzoeking ter inbeslagneming. -/
@[artikel "125i"]
def art125i_magDoorzoeken (d : Doorzoeking) (p : Zoekplaats) (w : Beslaglegger) : Bool := w.magDoorzoeken d p

/-- Art. 125j: vanaf de doorzochte plaats ook in een computer elders kijken, zover als wie daar werkt of woont er met toestemming van de
rechthebbende zelf bij kan. -/
@[artikel "125j" 1, artikel "125j" 2]
def art125j_elders (tijdensDoorzoeking nodigVoorWaarheid toegangVanafPlaats toestemmingRechthebbende : Bool) : Bool :=
  tijdensDoorzoeking && nodigVoorWaarheid && toegangVanafPlaats && toestemmingRechthebbende

/-- Art. 125k: een bevel om toegang te geven of te ontsleutelen, aan wie de beveiliging vermoedelijk kent. Nooit aan de verdachte; wie zich
kan verschonen hoeft niet te voldoen. -/
@[artikel "125k" 1, artikel "125k" 2, artikel "125k" 3]
def art125k_verplicht (onderzoekVordert vermoedelijkeKennis verdachte : Bool) (v : Verschoner) : Bool :=
  onderzoekVordert && vermoedelijkeKennis && !verdachte && !v.vrijgesteld

/-- De verdachte hoeft zijn wachtwoord niet te geven. -/
theorem art125k_nietVerdachte (o k : Bool) (v : Verschoner) : art125k_verplicht o k true v = false := by simp [art125k_verplicht]

/-- Art. 125l: gegevens van een geheimhouder: alleen met zijn toestemming, of voor zover het geheim niet wordt geschonden. -/
@[artikel "125l"]
def art125l_onderzoek (toestemming geheimhoudingStrektZichUit : Bool) : Bool := toestemming || !geheimhoudingStrektZichUit

/-- Art. 125la: berichten van klanten, gevonden bij een telecomaanbieder. Alleen de officier, met voorafgaande schriftelijke machtiging van de
rechter-commissaris, en alleen als zij met de verdachte of het feit te maken hebben. -/
@[artikel "125la"]
def art125la_kennisnemen (p : Poststuk) (feitMetGegevensGepleegd machtigingRC : Bool) : Bool :=
  (p.relevant || feitMetGegevensGepleegd) && machtigingRC

/-- Wie een mededeling krijgt (art. 125m lid 3). -/
@[artikel "125m" 3]
inductive Gegevensbetrokkene where
  | verdachte | verwerkingsverantwoordelijke | rechthebbendePlaats
  deriving DecidableEq, Repr

/-- Art. 125m lid 1, 2 en 4: moet de mededeling nu worden gedaan? Uitstel zolang het onderzoek zich verzet; de verdachte die het in het
dossier leest, krijgt haar niet apart. -/
@[artikel "125m" 1, artikel "125m" 2, artikel "125m" 4]
def Gegevensbetrokkene.mededeling (b : Gegevensbetrokkene) (uitreikingMogelijk onderzoekVerzet blijktUitProcesstukken : Bool) : Bool :=
  uitreikingMogelijk && !onderzoekVerzet && !(b == .verdachte && blijktUitProcesstukken)

/-- Art. 125m lid 5: wie het bevel van art. 125k krijgt, zwijgt daarover in het belang van het onderzoek. -/
@[artikel "125m" 5]
def art125m_geheimhouding (kreegBevel : Bool) : Bool := kreegBevel

/-- Ander gebruik van vastgelegde gegevens (art. 125n lid 3 en 126dd lid 1). -/
@[artikel "125n" 3]
inductive Anderegebruik where
  /-- a: een ander strafrechtelijk onderzoek; `geeindigd`: dat is afgelopen. -/
  | anderOnderzoek (geeindigd : Bool)
  /-- b: inzicht in betrokkenheid bij misdrijven; `opslagToegestaan`: de Wet politiegegevens laat opslag nog toe. -/
  | politiegegevens (opslagToegestaan : Bool)
  deriving DecidableEq, Repr

/-- Loopt het andere gebruik nog? -/
def Anderegebruik.loopt : Anderegebruik → Bool
  | .anderOnderzoek geeindigd => !geeindigd
  | .politiegegevens opslag => opslag

/-- Art. 125n lid 1, 2 en 4: moeten de gegevens worden vernietigd? Zodra zij geen betekenis hebben voor het onderzoek, tenzij de officier
ander gebruik heeft bepaald en dat nog loopt. -/
@[artikel "125n" 1, artikel "125n" 2, artikel "125n" 4]
def art125n_vernietigen (betekenis : Bool) (ander : Option Anderegebruik) : Bool := !betekenis && !ander.any (·.loopt)

/-! ## Art. 126–126fa: het strafrechtelijk financieel onderzoek -/

/-- Een strafrechtelijk financieel onderzoek (sfo). -/
@[artikel "126"]
structure FinancieelOnderzoek where
  feit : Feit
  /-- Lid 1: er kan voordeel van enig belang zijn verkregen. -/
  voordeelVanBelang : Bool
  /-- Lid 3 en 4: gemotiveerde vordering met een lijst van al beslagen voorwerpen. -/
  vorderingVolledig : Bool
  /-- Lid 3: gemotiveerde machtiging van de rechter-commissaris. -/
  machtigingRC : Bool
  deriving DecidableEq, Repr

/-- Art. 126 lid 1–4: is het sfo geldig ingesteld? Het dient de ontneming van art. 36e Sr. -/
@[artikel "126" 1, artikel "126" 2, artikel "126" 3, artikel "126" 4]
def FinancieelOnderzoek.ingesteld (o : FinancieelOnderzoek) : Bool :=
  o.feit.soort == .misdrijf && o.feit.boeteVan 5 && o.voordeelVanBelang && o.vorderingVolledig && o.machtigingRC

/-- **Beslag voor ontneming en het sfo hebben dezelfde ondergrens**: een misdrijf met een boete van de vijfde categorie. -/
theorem art126_zelfdeGrens (o : FinancieelOnderzoek) (h : o.ingesteld = true) :
    Beslaggrond.verhaalOntneming.mogelijk o.feit true true = true := by
  simp only [FinancieelOnderzoek.ingesteld, Bool.and_eq_true] at h
  simp [Beslaggrond.mogelijk, Beslaggrond.boetecategorie, h.1.1.1.1, h.1.1.1.2]

/-- Art. 126 lid 5: de officier houdt de rechter-commissaris op de hoogte; die licht zo nodig de rechtbank in, met bericht aan de
officier. -/
@[artikel "126" 5]
def art126_rechtbankInlichten (nodigVoorWaken : Bool) : Bool := nodigVoorWaken

/-- Art. 126a: wie moet op vordering opgave doen? Ieder, op vertoon van de machtiging, behalve de onderzochte zelf en wie zich kan
verschonen. Gevoelige persoonsgegevens (art. 126nd lid 2, derde zin) kunnen niet worden gevorderd. -/
@[artikel "126a" 1, artikel "126a" 2, artikel "126a" 3]
def art126a_verplicht (o : FinancieelOnderzoek) (afschriftGetoond onderzochte gevoelig : Bool) (v : Verschoner) : Bool :=
  o.ingesteld && afschriftGetoond && !onderzochte && !gevoelig && !v.vrijgesteld

/-- Art. 126a lid 4 en 5: de onderzochte krijgt vordering en machtiging bij zijn eerste verhoor; de ondervraagde derde zwijgt. Zo hoort de
onderzochte er mogelijk pas laat van. -/
@[artikel "126a" 4, artikel "126a" 5]
def art126a_afschrift (eersteVerhoor : Bool) : Bool := eersteVerhoor

/-- Art. 126b en 126c: wat tijdens het sfo zonder nieuwe rechterlijke machtiging kan. -/
@[artikel "126b" 1, artikel "126b" 2, artikel "126b" 3, artikel "126c" 1, artikel "126c" 2]
inductive SfoBevoegdheid where
  /-- Art. 126b lid 1: beslag voor ontneming. -/
  | beslagOntneming
  /-- Art. 126c: een plaats doorzoeken bij dringende noodzaak. -/
  | doorzoekenPlaats
  /-- Art. 126c: een woning, zonder toestemming van de bewoner. -/
  | doorzoekenWoning
  deriving DecidableEq, Repr

/-- Kan de officier dit tijdens het sfo zonder machtiging van de rechter-commissaris? Art. 126c lid 2 verklaart art. 97 lid 2–4 van
toepassing op het hele eerste lid. Lezing: voor elke doorzoeking op grond van art. 126c is dan de machtiging nodig. In de andere
lezing geldt dat, zoals bij art. 97, alleen voor de woning. -/
@[artikel "126b" 1, artikel "126c" 1, artikel "126c" 2]
def SfoBevoegdheid.zonderRechter : SfoBevoegdheid → Bool
  | .beslagOntneming => true
  | .doorzoekenPlaats | .doorzoekenWoning => false

/-- Het beslag volgt dan uit de last van de officier alleen, terwijl art. 103 buiten het sfo een machtiging vraagt. -/
theorem art126b_uitzondering103 (v : Voorwerp) (h : Bool) :
    Beslagmachtiging.geen.volstaat .verhaalOntneming v h true = true ∧
      Beslagmachtiging.geen.volstaat .verhaalOntneming v h = false := by cases h <;> cases v <;> decide

/-- Art. 126d: bij een geheimhouder gelden de grenzen van art. 98, maar ook stukken die het voordeel aantonen mogen mee. -/
@[artikel "126d"]
def art126d_brief (toestemming geheimhoudingStrektZichUit toontVoordeelAan : Bool) (p : Poststuk) : Bool :=
  art98_brief toestemming geheimhoudingStrektZichUit p || toontVoordeelAan

/-- Art. 126e: de rechtbank waakt tegen vertraging en kan op verzoek van de onderzochte snelle beëindiging bevelen; hij wordt gehoord zoals
in art. 36a lid 2. -/
@[artikel "126e" 1, artikel "126e" 2, artikel "126e" 3]
def art126e_beeindigen (verzoek nodeloosVertraagd : Bool) : Bool := verzoek && nodeloosVertraagd

/-- De stand van het onderzoek (art. 126f en 126fa). -/
@[artikel "126f", artikel "126fa"]
structure SfoVerloop where
  voltooidOfGrondeloos : Bool := false
  /-- Art. 126f lid 2: de einduitspraak was geen veroordeling. -/
  nietVeroordeeld : Bool := false
  /-- Art. 126f lid 2: later is alsnog veroordeeld voor het feit. -/
  alsnogVeroordeeld : Bool := false
  /-- Art. 126f lid 4: nieuwe machtiging op vordering. -/
  nadereMachtiging : Bool := false
  /-- Art. 126fa: er is uitspraak gedaan op de ontnemingsvordering; `some true`: die is onherroepelijk. -/
  ontnemingsuitspraak : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 126f lid 1–3 en 126fa lid 2: moet de officier sluiten? De sluiting is schriftelijk en wordt betekend. -/
@[artikel "126f" 1, artikel "126f" 2, artikel "126f" 3, artikel "126fa" 2]
def SfoVerloop.sluiten (s : SfoVerloop) : Bool :=
  s.voltooidOfGrondeloos || (s.nietVeroordeeld && !s.alsnogVeroordeeld) || s.ontnemingsuitspraak == some true

/-- Art. 126f lid 2, 4 en 5 en 126fa lid 1: kan een gesloten onderzoek heropend worden? Na een latere veroordeling, met een nadere machtiging
of nadat op de ontnemingsvordering is beslist (zolang die uitspraak niet onherroepelijk is). -/
@[artikel "126f" 2, artikel "126f" 4, artikel "126f" 5, artikel "126fa" 1]
def SfoVerloop.heropenen (s : SfoVerloop) : Bool :=
  s.ontnemingsuitspraak != some true && (s.alsnogVeroordeeld || s.nadereMachtiging || s.ontnemingsuitspraak == some false)

end Wetgeving.WetboekVanStrafvordering
