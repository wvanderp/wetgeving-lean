import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Strafbepaling

/-!
# Wetboek van Strafrecht, Boek 2, titel I–IV: staat, Koning, bevriende staten en staatsrechten (art. 92–130b)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

Art. 111–113, 118 en 119 zijn vervallen. "Aanslag" is het begrip van art. 79 (`art79_aanslag`), "samenspanning" dat van
art. 80 (`art80_samenspanning`) en "omwenteling" dat van art. 80bis. Ze komen hier als feit binnen.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Titel I: veiligheid van de staat -/

/-- Art. 92: aanslag op het leven of de vrijheid van de Koning, de regerende Koningin of de Regent. -/
@[artikel "92"]
def art92 : Strafbepaling := strafbaar sr!"92" 0 levenslangOfBoete

/-- Art. 92: het oogmerk is hen van leven of vrijheid te beroven of ongeschikt te maken tot regeren. -/
@[artikel "92"]
def art92_vervuld (aanslag oogmerkLevenOfVrijheid oogmerkOngeschiktMaken : Bool) : Bool :=
  aanslag && (oogmerkLevenOfVrijheid || oogmerkOngeschiktMaken)

/-- Art. 93: aanslag om het Rijk onder vreemde heerschappij te brengen of een deel af te scheiden. -/
@[artikel "93"]
def art93 : Strafbepaling := strafbaar sr!"93" 0 levenslangOfBoete

/-- Art. 93: de bestanddelen. -/
@[artikel "93"]
def art93_vervuld (aanslag oogmerkVreemdeHeerschappij oogmerkAfscheiding : Bool) : Bool :=
  aanslag && (oogmerkVreemdeHeerschappij || oogmerkAfscheiding)

/-- Art. 94: aanslag om de grondwettige regeringsvorm of de troonopvolging te vernietigen of onwettig te veranderen. -/
@[artikel "94"]
def art94 : Strafbepaling := strafbaar sr!"94" 0 levenslangOfBoete

/-- Art. 94: het oogmerk is een omwenteling (art. 80bis). -/
@[artikel "94"]
def art94_vervuld (aanslag oogmerkOmwenteling : Bool) : Bool := aanslag && oogmerkOmwenteling

/-- Wat iemand een vergadering van een staatsorgaan aandoet (art. 95, 95a, 121, 121a, 123–124a). -/
@[artikel "95"]
structure Vergaderingsdwang where
  geweldOfBedreiging : Bool
  uiteenjagen : Bool := false
  totBesluitDwingen : Bool := false
  lidVerwijderen : Bool := false
  /-- Een lid opzettelijk verhinderen de vergadering bij te wonen of er vrij zijn plicht te vervullen. -/
  lidVerhinderen : Bool := false
  deriving DecidableEq, Repr

/-- De gedraging die deze artikelen gemeen hebben. -/
@[artikel "95", artikel "95a", artikel "121", artikel "121a", artikel "123", artikel "123a", artikel "124", artikel "124a"]
def Vergaderingsdwang.vervuld (d : Vergaderingsdwang) : Bool :=
  d.geweldOfBedreiging && (d.uiteenjagen || d.totBesluitDwingen || d.lidVerwijderen || d.lidVerhinderen)

/-- Art. 95: de regeringsraad. -/
@[artikel "95"]
def art95 : Strafbepaling := strafbaar sr!"95" 0 levenslangOfBoete

/-- Art. 95a: de raad van ministers. -/
@[artikel "95a"]
def art95a : Strafbepaling := strafbaar sr!"95a" 0 levenslangOfBoete

/-- Art. 96 lid 1: samenspanning tot een misdrijf van art. 92–95a. -/
@[artikel "96" 1]
def art96_lid1 : Strafbepaling := strafbaar sr!"96" 1 (gevangenisOfBoete (jaar 10) .vijfde)

/-- Art. 96 lid 1: de bestanddelen. -/
@[artikel "96" 1]
def art96_lid1_vervuld (samenspanning : Bool) (tot : Artikelnr) : Bool := samenspanning && srs!"92 t/m 95a".bevat tot

/-- Art. 96 lid 2: handelingen die een misdrijf van art. 92–95a voorbereiden. -/
@[artikel "96" 2]
inductive Voorbereidingshandeling where
  /-- 1°: een ander trachten te bewegen het misdrijf te plegen of eraan mee te werken. -/
  | anderBewegen
  /-- 2°: zich of anderen gelegenheid, middelen of inlichtingen trachten te verschaffen. -/
  | middelenVerschaffen
  /-- 3°: voorwerpen voorhanden hebben die, naar de dader weet, voor het misdrijf zijn bestemd. -/
  | voorwerpen (weetBestemming : Bool)
  /-- 4°: plannen in gereedheid brengen of onder zich hebben. -/
  | plannen (bestemdVoorAnderen : Bool)
  /-- 5°: een maatregel van de regering trachten te beletten, belemmeren of verijdelen. -/
  | regeringsmaatregelTegenwerken
  deriving DecidableEq, Repr

/-- Art. 96 lid 2: is de handeling strafbaar, gegeven het oogmerk om het misdrijf voor te bereiden of te bevorderen? -/
@[artikel "96" 2]
def Voorbereidingshandeling.strafbaar (oogmerk : Bool) : Voorbereidingshandeling → Bool
  | .voorwerpen w => oogmerk && w
  | .plannen a => oogmerk && a
  | _ => oogmerk

/-- Art. 96 lid 2: dezelfde straf als voor samenspanning. -/
@[artikel "96" 2]
def art96_lid2 : Strafbepaling := strafbaar sr!"96" 2 art96_lid1.straf

/-- Art. 97 lid 1: een buitenlandse mogendheid bewegen tot oorlog tegen de staat, of haar daarbij helpen. -/
@[artikel "97" 1]
def art97_lid1 : Strafbepaling := strafbaar sr!"97" 1 levenslangOfBoete

/-- Art. 97 lid 1: in verbinding treden met een van de vier oogmerken. -/
@[artikel "97" 1]
def art97_lid1_vervuld (inVerbinding bewegen versterken hulpToezeggen helpenVoorbereiden : Bool) : Bool :=
  inVerbinding && (bewegen || versterken || hulpToezeggen || helpenVoorbereiden)

/-- Art. 97 lid 2: voorbereiding van lid 1. -/
@[artikel "97" 2]
def art97_lid2 : Strafbepaling := strafbaar sr!"97" 2 (gevangenisOfBoete (jaar 10) .vijfde)

/-- Art. 97a: contact met het buitenland om een omwenteling te steunen, voor te bereiden of teweeg te brengen. -/
@[artikel "97a"]
def art97a : Strafbepaling := strafbaar sr!"97a" 0 levenslangOfBoete

/-- Art. 97a: de bestanddelen. -/
@[artikel "97a"]
def art97a_vervuld (inVerbindingMetBuitenland steunVragen versterken hulpToezeggenOfVerlenen omwentelingVoorbereiden : Bool) :
    Bool :=
  inVerbindingMetBuitenland && (steunVragen || versterken || hulpToezeggenOfVerlenen || omwentelingVoorbereiden)

/-- Art. 97b: voorwerpen die een omwenteling steunen. -/
@[artikel "97b"]
def art97b : Strafbepaling := strafbaar sr!"97b" 0 (gevangenisOfBoete (jaar 10) .vijfde)

/-- Art. 97b: onder 1° invoeren; onder 2° bezit of handel, als het voorwerp met die bestemming is ingevoerd of vanuit het
buitenland daartoe is bestemd. De wetenschap of ernstige reden tot vermoeden slaat bij 2° ook op die herkomst. -/
@[artikel "97b"]
def art97b_vervuld (geschiktVoorSteun weetOfErnstigVermoeden invoeren bezitOfHandel buitenlandseHerkomstOfBestemming : Bool) :
    Bool :=
  geschiktVoorSteun && weetOfErnstigVermoeden && (invoeren || (bezitOfHandel && buitenlandseHerkomstOfBestemming))

/-- De geheimen van art. 98: een inlichting, een voorwerp waaraan zij kan worden ontleend, of gegevens. -/
@[artikel "98"]
inductive Staatsgeheim where
  /-- Lid 1: het belang van de staat of zijn bondgenoten gebiedt geheimhouding (zie ook art. 80quater). -/
  | geheimhoudingGeboden
  /-- Lid 2: afkomstig van een verboden plaats en van belang voor de veiligheid. -/
  | vanVerbodenPlaats
  deriving DecidableEq, Repr

/-- Art. 98: opzettelijk verstrekken aan een onbevoegde. -/
@[artikel "98" 1]
def art98_lid1 : Strafbepaling := strafbaar sr!"98" 1 (gevangenisOfBoete (jaar 8) .vijfde)

/-- Art. 98 lid 2: dezelfde straf. -/
@[artikel "98" 2]
def art98_lid2 : Strafbepaling := strafbaar sr!"98" 2 art98_lid1.straf

/-- Art. 98: welk lid geldt? -/
@[artikel "98" 1, artikel "98" 2]
def art98_toepasselijk (g : Staatsgeheim) (opzettelijkVerstrekt ontvangerOnbevoegd weetOfMoetVermoeden : Bool) :
    Option Strafbepaling :=
  (match g with | .geheimhoudingGeboden => art98_lid1 | .vanVerbodenPlaats => art98_lid2).als
    (opzettelijkVerstrekt && ontvangerOnbevoegd && weetOfMoetVermoeden)

/-- Art. 98a lid 1: een geheim openbaar maken of aan het buitenland verstrekken. -/
@[artikel "98a" 1]
def art98a_lid1 : Strafbepaling := strafbaar sr!"98a" 1 (gevangenisOfBoete (jaar 15) .vijfde)

/-- Art. 98a lid 2: in tijd van oorlog, of in dienst of opdracht van het buitenland. -/
@[artikel "98a" 2]
def art98a_lid2 : Strafbepaling := strafbaar sr!"98a" 2 levenslangOfBoete

/-- Art. 98a lid 3: voorbereiding. -/
@[artikel "98a" 3]
def art98a_lid3 : Strafbepaling := strafbaar sr!"98a" 3 (gevangenisOfBoete (jaar 6) .vijfde)

/-- De feiten van art. 98a. -/
@[artikel "98a"]
structure Geheimschending where
  opzettelijkOpenbaar : Bool := false
  /-- Opzettelijk en onbevoegd verstrekt aan het buitenland, of aan iemand via wie het daar bekend kan worden. -/
  opzettelijkNaarBuitenland : Bool := false
  weetOfMoetVermoeden : Bool := true
  voorbereiding : Bool := false
  oorlogstijd : Bool := false
  inBuitenlandseDienst : Bool := false
  deriving DecidableEq, Repr

/-- Art. 98a: welk lid geldt? -/
@[artikel "98a" 1, artikel "98a" 2, artikel "98a" 3]
def Geheimschending.toepasselijk (f : Geheimschending) : Option Strafbepaling :=
  if (f.opzettelijkOpenbaar || f.opzettelijkNaarBuitenland) && f.weetOfMoetVermoeden then
    some (if f.oorlogstijd || f.inBuitenlandseDienst then art98a_lid2 else art98a_lid1)
  else art98a_lid3.als f.voorbereiding

/-- Art. 98b: door schuld openbaar of bij een onbevoegde terechtgekomen. -/
@[artikel "98b"]
def art98b : Strafbepaling := strafbaar sr!"98b" 0 (gevangenisOfBoete (jaar 1) .derde)

/-- Art. 98b: de bestanddelen. -/
@[artikel "98b"]
def art98b_vervuld (aanSchuldTeWijten openbaarOfBijOnbevoegde : Bool) : Bool := aanSchuldTeWijten && openbaarOfBijOnbevoegde

/-- Art. 98c: onbevoegd een geheim houden of zoeken, of heimelijk op een verboden plaats komen. -/
@[artikel "98c" 1]
def art98c : Strafbepaling := strafbaar sr!"98c" 1 (gevangenisOfBoete (jaar 8) .vijfde)

/-- Art. 98c: het derde onderdeel vervalt als blijkt dat het oogmerk op een geheim ontbrak (lid 2). -/
@[artikel "98c" 1, artikel "98c" 2]
def art98c_vervuld (gerechtigd opzettelijkHouden handelingMetOogmerk heimelijkOpVerbodenPlaats blijktGeenOogmerk : Bool) : Bool :=
  (!gerechtigd && (opzettelijkHouden || handelingMetOogmerk)) || (heimelijkOpVerbodenPlaats && !blijktGeenOogmerk)

/-- **Bij een verboden plaats draait het bewijs om.** Is over het oogmerk niets gebleken, dan is heimelijk binnenkomen toch
strafbaar. -/
theorem art98c_bewijslast (g : Bool) : art98c_vervuld g false false true false = true := by cases g <;> rfl

/-- **Een staatsgeheim onbevoegd in huis hebben is zwaarder bedreigd dan voorbereiden het aan het buitenland te geven.** Art. 98 en 98c gingen op
15 mei 2025 van zes naar acht jaar, art. 98a lid 3 niet. -/
theorem art98a_lid3_lichterDan98c : art98a_lid3.gevangenis = jaar 6 ∧ art98a_lid3.gevangenis < art98c.gevangenis := by decide

/-- Art. 98d lid 1: spionage: handelen voor een buitenlandse mogendheid. -/
@[artikel "98d" 1]
def art98d_lid1 : Strafbepaling := strafbaar sr!"98d" 1 (gevangenisOfBoete (jaar 8) .vijfde)
/-- Art. 98d lid 2: een ander daartoe bewegen. -/
@[artikel "98d" 2]
def art98d_lid2 : Strafbepaling := strafbaar sr!"98d" 2 art98d_lid1.straf
/-- Art. 98d lid 3: in tijd van oorlog, of met zwaar letsel of de dood als gevolg. -/
@[artikel "98d" 3]
def art98d_lid3 : Strafbepaling := strafbaar sr!"98d" 3 (gevangenisOfBoete (jaar 12) .vijfde)

/-- De feiten van art. 98d. -/
@[artikel "98d"]
structure Spionage where
  /-- Hij weet dat er gevaar is te duchten voor de veiligheid van staat, bondgenoten of een volkenrechtelijke organisatie, de vitale
  infrastructuur, hoogwaardige technologie of personen. -/
  weetVanGevaar : Bool := true
  opzettelijk : Bool := true
  /-- In heimelijke betrokkenheid met een buitenlandse mogendheid. -/
  heimelijkMetMogendheid : Bool
  /-- Lid 1 onder 1°. -/
  schadetoebrengendeHandelingen : Bool := false
  /-- Lid 1 onder 2°: inlichtingen, een voorwerp of gegevens verstrekt, onmiddellijk of middellijk. Geheim hoeven die niet te zijn. -/
  inlichtingenVerstrekt : Bool := false
  /-- Lid 2. -/
  anderBewogen : Bool := false
  /-- Lid 3 onder a. -/
  oorlogstijd : Bool := false
  gevolg : Letselgevolg := .geen
  deriving DecidableEq, Repr

/-- Art. 98d: welk lid geldt? -/
@[artikel "98d" 1, artikel "98d" 2, artikel "98d" 3]
def Spionage.toepasselijk (s : Spionage) : Option Strafbepaling :=
  let lid1 := s.weetVanGevaar && s.opzettelijk && s.heimelijkMetMogendheid && (s.schadetoebrengendeHandelingen || s.inlichtingenVerstrekt)
  (if s.oorlogstijd || s.gevolg == .zwaarLetsel || s.gevolg == .dood then art98d_lid3 else if lid1 then art98d_lid1 else art98d_lid2).als
    (lid1 || s.anderBewogen)

/-- **Wie voor een vreemde staat openbare gegevens over landgenoten verzamelt, is sinds 15 mei 2025 een spion.** Art. 98 vraagt een geheim;
art. 98d vraagt alleen heimelijke betrokkenheid en weten van het gevaar. Openlijk werken voor een ambassade valt er
buiten. -/
theorem art98d_zonderGeheim :
    ({ heimelijkMetMogendheid := true, inlichtingenVerstrekt := true } : Spionage).toepasselijk = some art98d_lid1 ∧
    ({ heimelijkMetMogendheid := false, inlichtingenVerstrekt := true } : Spionage).toepasselijk = none ∧
    art98d_lid1.straf = art98_lid1.straf ∧ art98d_lid1.voorbereidingStrafbaar = true := by decide

/-- Art. 99: een onderhandeling met het buitenland opzettelijk ten nadele van de staat voeren. -/
@[artikel "99"]
def art99 : Strafbepaling := strafbaar sr!"99" 0 (gevangenisOfBoete (jaar 15) .vijfde)

/-- Art. 99: de bestanddelen. -/
@[artikel "99"]
def art99_vervuld (opgedragenVanRegeringswege opzettelijkNadelig : Bool) : Bool := opgedragenVanRegeringswege && opzettelijkNadelig

/-- Art. 100 onder 1°: Nederland in een oorlog slepen of een neutraliteitsvoorschrift overtreden. -/
@[artikel "100"]
def art100_onder1 : Strafbepaling := strafbaar sr!"100" 0 (gevangenisOfBoete (jaar 10) .vijfde) 1

/-- Art. 100 onder 2°: in oorlogstijd een veiligheidsvoorschrift overtreden. -/
@[artikel "100"]
def art100_onder2 : Strafbepaling := strafbaar sr!"100" 0 art100_onder1.straf 2

/-- Art. 100: welk onderdeel geldt? De opzet slaat op elk van de gedragingen. -/
@[artikel "100"]
def art100_toepasselijk (opzet oorlogElders gevaarVoorBetrokkenheid neutraliteitOvertreden oorlogNederland
    veiligheidsvoorschriftOvertreden : Bool) : Option Strafbepaling :=
  art100_onder1.als (opzet && oorlogElders && (gevaarVoorBetrokkenheid || neutraliteitOvertreden)) <|>
    art100_onder2.als (opzet && oorlogNederland && veiligheidsvoorschriftOvertreden)

/-- Art. 101: vrijwillige krijgsdienst bij een mogendheid waarmee oorlog dreigt. -/
@[artikel "101"]
def art101 : Strafbepaling := strafbaar sr!"101" 0 (gevangenisOfBoete (jaar 15) .vijfde)

/-- Art. 101: alleen voor Nederlanders, en alleen als de oorlog uitbreekt. -/
@[artikel "101"]
def art101_vervuld (nederlander vrijwilligInDienst vooruitzichtOpOorlog oorlogUitgebroken : Bool) : Bool :=
  nederlander && vrijwilligInDienst && vooruitzichtOpOorlog && oorlogUitgebroken

/-- Art. 102: in oorlogstijd opzettelijk de vijand helpen of de staat benadelen. -/
@[artikel "102"]
def art102 : Strafbepaling := strafbaar sr!"102" 0 levenslangOfBoete

/-- Art. 102: de bestanddelen. -/
@[artikel "102"]
def art102_vervuld (opzet oorlogstijd vijandGeholpen staatBenadeeld : Bool) : Bool :=
  opzet && oorlogstijd && (vijandGeholpen || staatBenadeeld)

/-- Art. 103: samenspanning tot art. 102. -/
@[artikel "103"]
def art103 : Strafbepaling := strafbaar sr!"103" 0 (gevangenisOfBoete (jaar 10) .vijfde)

/-- Art. 103a: niet strafbaar is wie redelijkerwijs overtuigd was het Nederlandse belang niet te schaden. Dit geldt voor
art. 102 en 103. -/
@[artikel "103a"]
def art103a_nietStrafbaar (artikel : Artikelnr) (redelijkeOvertuiging : Bool) : Bool :=
  redelijkeOvertuiging && srs!"102, 103".bevat artikel

/-- Art. 104: een verspieder of deserteur helpen, zonder het oogmerk van art. 102. -/
@[artikel "104"]
def art104 : Strafbepaling := strafbaar sr!"104" 0 (gevangenisOfBoete (jaar 6) .vijfde)

/-- Art. 104: de bestanddelen. -/
@[artikel "104"]
def art104_vervuld (opzet oorlogstijd oogmerkHulpOfNadeel verspiederGeholpen desertieBevorderd : Bool) : Bool :=
  opzet && oorlogstijd && !oogmerkHulpOfNadeel && (verspiederGeholpen || desertieBevorderd)

/-- **De strafuitsluiting voor het zware feit geldt niet voor het lichte.** Wie in redelijke overtuiging de vijand hielp, is
niet strafbaar; wie in dezelfde overtuiging een verspieder verborg zonder de vijand te willen helpen, wel. -/
theorem art103a_nietVoor104 : art103a_nietStrafbaar sr!"102" true = true ∧ art103a_nietStrafbaar sr!"104" true = false := by
  decide

/-- Art. 105 lid 1: bedrog bij leveringen aan de krijgsmacht in oorlogstijd. -/
@[artikel "105" 1]
def art105_lid1 : Strafbepaling := strafbaar sr!"105" 1 (gevangenisOfBoete (jaar 12) .vijfde)

/-- Art. 105 lid 2: de toezichthouder die het bedrog opzettelijk toelaat. -/
@[artikel "105" 2]
def art105_lid2 : Strafbepaling := strafbaar sr!"105" 2 art105_lid1.straf

/-- Art. 105: welk lid geldt? -/
@[artikel "105" 1, artikel "105" 2]
def art105_toepasselijk (oorlogstijd bedrogGepleegd toezichthouder opzettelijkToegelaten : Bool) : Option Strafbepaling :=
  art105_lid1.als (oorlogstijd && bedrogGepleegd) <|> art105_lid2.als (oorlogstijd && toezichthouder && opzettelijkToegelaten)

/-- Art. 106: de bijkomende straffen bij titel I. -/
@[artikel "106" 1, artikel "106" 2, artikel "106" 3]
def art106_bijkomend (a : Artikelnr) : Bijkomend :=
  if a == sr!"92" then { rechten := rechten1tot4 }
  else if srs!"93 t/m 103".bevat a then { rechten := rechten1tot3 }
  else if a == sr!"105" then { rechten := rechten1tot4, beroep := true, openbaarmaking := true }
  else {}

/-- **Hulp aan een verspieder valt tussen de leden van art. 106 door.** Voor art. 104 is geen ontzetting mogelijk, voor de
artikelen ervoor en erna wel. -/
theorem art106_104Ontbreekt : art106_bijkomend sr!"104" = {} ∧ art106_bijkomend sr!"103" ≠ {} ∧
    art106_bijkomend sr!"105" ≠ {} := by decide

/-- Art. 107: art. 102–105 gelden ook voor feiten tegen de bondgenoten in een gemeenschappelijke oorlog. -/
@[artikel "107"]
def art107_ookBondgenoten (a : Artikelnr) (gemeenschappelijkeOorlog : Bool) : Bool :=
  gemeenschappelijkeOorlog && srs!"102 t/m 105".bevat a

/-- Art. 107a: bepalingen die ook gelden bij een gewapend conflict dat geen oorlog is, waarbij Nederland betrokken is ter
zelfverdediging of voor herstel van vrede en veiligheid. -/
@[artikel "107a"]
def art107a_overeenkomstig (p : Wetsplaats) : Bool :=
  (p.artikel == sr!"100" && p.onderdeel == 2) || srs!"101 t/m 107".bevat p.artikel

/-- Art. 107a: geldt een oorlogsbepaling in deze toestand? -/
@[artikel "107a"]
def art107a_geldt (p : Wetsplaats) (oorlog gewapendConflictZelfverdedigingOfHerstel : Bool) : Bool :=
  oorlog || (gewapendConflictZelfverdedigingOfHerstel && art107a_overeenkomstig p)

/-- **Geheimen lekken of spioneren tijdens een vredesmissie is dat niet "in tijd van oorlog".** Art. 107a noemt art. 98a en 98d niet; de
strafverzwaring daar werkt bij een gewapend conflict dus niet. -/
theorem art107a_zonder98a : art107a_geldt art98a_lid2.plaats false true = false ∧ art107a_geldt art98d_lid3.plaats false true = false ∧
    art107a_geldt art102.plaats false true = true := by decide

/-! ## Titel II: de koninklijke waardigheid -/

/-- Art. 108 lid 1: aanslag op het leven of de vrijheid van de echtgenoot van de Koning, de vermoedelijke opvolger of diens
echtgenoot. -/
@[artikel "108" 1]
def art108_lid1 : Strafbepaling := strafbaar sr!"108" 1 (gevangenisOfBoete (jaar 15) .vijfde)

/-- Art. 108 lid 2: met de dood als gevolg, of met voorbedachten rade. -/
@[artikel "108" 2]
def art108_lid2 : Strafbepaling := strafbaar sr!"108" 2 levenslangOfBoete

/-- Een aanslag op een beschermde persoon (art. 108, 115 en 117). -/
@[artikel "108", artikel "115", artikel "117"]
structure Persoonsaanslag where
  opLeven : Bool := false
  opVrijheid : Bool := false
  dood : Bool := false
  voorbedachtenRade : Bool := false
  deriving DecidableEq, Repr

/-- Lid 1 of lid 2 van art. 108, 115 of 117. De zwaardere straf geldt alleen bij een aanslag op het leven. -/
@[artikel "108" 1, artikel "108" 2, artikel "115" 1, artikel "115" 2, artikel "117" 1, artikel "117" 2]
def Persoonsaanslag.toepasselijk (a : Persoonsaanslag) (lid1 lid2 : Strafbepaling) : Option Strafbepaling :=
  if a.opLeven && (a.dood || a.voorbedachtenRade) then some lid2 else lid1.als (a.opLeven || a.opVrijheid)

/-- **Een vrijheidsaanslag met dodelijke afloop valt onder lid 1.** Lid 2 spreekt alleen van "de aanslag op het leven". -/
theorem Persoonsaanslag.vrijheidMetDood (l1 l2 : Strafbepaling) :
    ({ opVrijheid := true, dood := true } : Persoonsaanslag).toepasselijk l1 l2 = some l1 := rfl

/-- Art. 109: feitelijke aanranding van de Koning. -/
@[artikel "109"]
def art109 : Strafbepaling := strafbaar sr!"109" 0 (gevangenisOfBoete (jaar 7 + maand 6) .vijfde)

/-- Art. 110: feitelijke aanranding van de echtgenoot, de vermoedelijke opvolger, diens echtgenoot of de Regent. -/
@[artikel "110"]
def art110 : Strafbepaling := strafbaar sr!"110" 0 (gevangenisOfBoete (jaar 6) .vijfde)

/-- Art. 109, 110, 116 en 117a: de feitelijke aanranding telt alleen als geen zwaardere strafbepaling geldt. -/
@[artikel "109", artikel "110", artikel "116", artikel "117a"]
def aanranding_vervuld (feitelijkeAanranding zwaardereBepalingGeldt : Bool) : Bool :=
  feitelijkeAanranding && !zwaardereBepalingGeldt

/-- Art. 114: ontzetting van de rechten onder 1° tot en met 4°. -/
@[artikel "114"]
def art114_bijkomend (a : Artikelnr) : Bijkomend := if srs!"108, 109, 110".bevat a then { rechten := rechten1tot4 } else {}

/-- Art. 114a: de straf bij een terroristisch oogmerk, voor art. 108 lid 1, 109 en 110. -/
@[artikel "114a"]
def art114a (b : Strafbepaling) (o : Oogmerk) : Option Strafbepaling :=
  (strafbaar sr!"114a" 0 b.straf.terroristischVerzwaard).als (o.terroristisch && [art108_lid1, art109, art110].contains b)

/-- Art. 114b lid 1: samenspanning tot art. 108 met terroristisch oogmerk. -/
@[artikel "114b" 1]
def art114b_lid1 : Strafbepaling := strafbaar sr!"114b" 1 (gevangenisOfBoete (jaar 10) .vijfde)

/-- Art. 114b lid 2: de voorbereidingshandelingen van art. 96 lid 2, met dezelfde straf. -/
@[artikel "114b" 2]
def art114b_lid2 : Strafbepaling := strafbaar sr!"114b" 2 art114b_lid1.straf

/-- Art. 114b: welk lid geldt? -/
@[artikel "114b" 1, artikel "114b" 2]
def art114b_toepasselijk (o : Oogmerk) (samenspanning : Bool) (h : Option Voorbereidingshandeling) : Option Strafbepaling :=
  if o.terroristisch then art114b_lid1.als samenspanning <|> art114b_lid2.als (h.any (·.strafbaar true)) else none

/-! ## Titel III: hoofden van bevriende staten en internationaal beschermde personen -/

/-- Art. 115 lid 1: aanslag op het hoofd van een bevriende staat (art. 87). -/
@[artikel "115" 1]
def art115_lid1 : Strafbepaling := strafbaar sr!"115" 1 (gevangenisOfBoete (jaar 15) .vijfde)

/-- Art. 115 lid 2: met de dood als gevolg, of met voorbedachten rade. -/
@[artikel "115" 2]
def art115_lid2 : Strafbepaling := strafbaar sr!"115" 2 levenslangOfBoete

/-- Art. 116: feitelijke aanranding van het hoofd van een bevriende staat. -/
@[artikel "116"]
def art116 : Strafbepaling := strafbaar sr!"116" 0 (gevangenisOfBoete (jaar 6) .vijfde)

/-- Art. 117 lid 1: aanslag op een internationaal beschermd persoon (art. 87a). -/
@[artikel "117" 1]
def art117_lid1 : Strafbepaling := strafbaar sr!"117" 1 (gevangenisOfBoete (jaar 12) .vijfde)

/-- Art. 117 lid 2: met de dood als gevolg, of met voorbedachten rade. -/
@[artikel "117" 2]
def art117_lid2 : Strafbepaling := strafbaar sr!"117" 2 levenslangOfBoete

/-- Art. 117a: feitelijke aanranding van een internationaal beschermd persoon. -/
@[artikel "117a"]
def art117a : Strafbepaling := strafbaar sr!"117a" 0 (gevangenisOfBoete (jaar 3) .vierde)

/-- Art. 117b: geweld tegen beschermde goederen (art. 87b). -/
@[artikel "117b"]
def art117b : Strafbepaling := strafbaar sr!"117b" 0 (gevangenisOfBoete (jaar 8) .vijfde)

/-- Art. 117b: alleen als er gevaar voor de veiligheid of vrijheid van de persoon te duchten is. -/
@[artikel "117b"]
def art117b_vervuld (opzettelijkGeweld beschermdeGoederen gevaarVoorPersoon : Bool) : Bool :=
  opzettelijkGeweld && beschermdeGoederen && gevaarVoorPersoon

/-- Art. 120 en 120c: ontzetting bij titel III. Bij internationaal beschermde personen alleen van het kiesrecht, en alleen
bij een terroristisch oogmerk. -/
@[artikel "120", artikel "120c"]
def art120_bijkomend (a : Artikelnr) (terroristisch : Bool) : Bijkomend :=
  if srs!"115, 116".bevat a then { rechten := rechten1tot4 }
  else if (srs!"117, 117a, 117b".bevat a && terroristisch) || a == sr!"120b" then { rechten := [.kiesrecht] }
  else {}

/-- Art. 120a: de straf bij een terroristisch oogmerk. -/
@[artikel "120a"]
def art120a (b : Strafbepaling) (o : Oogmerk) : Option Strafbepaling :=
  (strafbaar sr!"120a" 0 b.straf.terroristischVerzwaard).als
    (o.terroristisch && [art115_lid1, art116, art117_lid1, art117a, art117b].contains b)

/-- Art. 120b lid 1: samenspanning tot art. 115 en 117 met terroristisch oogmerk. -/
@[artikel "120b" 1]
def art120b_lid1 : Strafbepaling := strafbaar sr!"120b" 1 (gevangenisOfBoete (jaar 10) .vijfde)

/-- Art. 120b lid 2: de voorbereidingshandelingen van art. 96 lid 2. -/
@[artikel "120b" 2]
def art120b_lid2 : Strafbepaling := strafbaar sr!"120b" 2 art120b_lid1.straf

/-- **Drie jaar verschil wordt levenslang tegen achttien jaar.** Een aanslag op een staatshoofd (vijftien jaar) wordt met
terroristisch oogmerk levenslang; op een diplomaat (twaalf jaar) wordt zij achttien jaar. -/
theorem art120a_sprong (o : Oogmerk) (h : o.terroristisch = true) :
    (art120a art115_lid1 o).map (·.straf) = some levenslangOfBoete ∧
    (art120a art117_lid1 o).map (·.straf) = some (gevangenisOfBoete (jaar 18) .vijfde) := by
  simp only [art120a, h]; decide

/-! ## Titel IV: staatsplichten en staatsrechten -/

/-- Art. 121: dwang tegen de kamers der Staten-Generaal, hun leden, ministers of staatssecretarissen. -/
@[artikel "121"]
def art121 : Strafbepaling := strafbaar sr!"121" 0 levenslangOfBoete

/-- Art. 121a: hetzelfde bij een commissie uit de kamers. -/
@[artikel "121a"]
def art121a : Strafbepaling := strafbaar sr!"121a" 0 (gevangenisOfBoete (jaar 9) .vijfde)

/-- Art. 122 lid 1: samenspanning tot art. 121. -/
@[artikel "122" 1]
def art122_lid1 : Strafbepaling := strafbaar sr!"122" 1 (gevangenisOfBoete (jaar 10) .vijfde)

/-- Art. 122 lid 2: de voorbereidingshandelingen van art. 96 lid 2. -/
@[artikel "122" 2]
def art122_lid2 : Strafbepaling := strafbaar sr!"122" 2 art122_lid1.straf

/-- Art. 123: dwang tegen provinciale staten, hun leden, voorzitter of een gedeputeerde. -/
@[artikel "123"]
def art123 : Strafbepaling := strafbaar sr!"123" 0 (gevangenisOfBoete (jaar 9) .vijfde)

/-- Art. 123a: hetzelfde bij een commissie van provinciale staten. -/
@[artikel "123a"]
def art123a : Strafbepaling := strafbaar sr!"123a" 0 (gevangenisOfBoete (jaar 4) .vierde)

/-- Art. 124: dwang tegen de gemeenteraad, zijn leden, voorzitter of een wethouder. -/
@[artikel "124"]
def art124 : Strafbepaling := strafbaar sr!"124" 0 (gevangenisOfBoete (jaar 9) .vijfde)

/-- Art. 124a: hetzelfde bij een raadscommissie. -/
@[artikel "124a"]
def art124a : Strafbepaling := strafbaar sr!"124a" 0 (gevangenisOfBoete (jaar 4) .vierde)

/-- Wiens vergadering of aanwezigheid deze artikelen beschermen. -/
@[artikel "95", artikel "95a", artikel "121", artikel "121a", artikel "123", artikel "123a", artikel "124", artikel "124a"]
inductive Staatsorgaan where
  | regeringsraad | ministerraad | kamers | kamercommissie | provincialeStaten | statencommissie | gemeenteraad
  | raadscommissie
  deriving DecidableEq, Repr

/-- De strafbepaling bij het orgaan. -/
@[artikel "95", artikel "95a", artikel "121", artikel "121a", artikel "123", artikel "123a", artikel "124", artikel "124a"]
def Staatsorgaan.bepaling : Staatsorgaan → Strafbepaling
  | .regeringsraad => art95 | .ministerraad => art95a | .kamers => art121 | .kamercommissie => art121a
  | .provincialeStaten => art123 | .statencommissie => art123a | .gemeenteraad => art124 | .raadscommissie => art124a

/-- Geweld of bedreiging tegen een vergadering: welke bepaling geldt? -/
def Vergaderingsdwang.toepasselijk (d : Vergaderingsdwang) (o : Staatsorgaan) : Option Strafbepaling := o.bepaling.als d.vervuld

/-- Art. 125: iemand met geweld of bedreiging het kiesrecht beletten. -/
@[artikel "125"]
def art125 : Strafbepaling := strafbaar sr!"125" 0 (gevangenisOfBoete (jaar 1) .derde)

/-- Art. 126 lid 1: een kiezer omkopen. -/
@[artikel "126" 1]
def art126_lid1 : Strafbepaling := strafbaar sr!"126" 1 (gevangenisOfBoete (maand 6) .derde)

/-- Art. 126 lid 2: de kiezer of gemachtigde die zich laat omkopen. -/
@[artikel "126" 2]
def art126_lid2 : Strafbepaling := strafbaar sr!"126" 2 art126_lid1.straf

/-- Art. 127: bedrog waardoor een stem ongeldig wordt of naar een ander gaat. -/
@[artikel "127"]
def art127 : Strafbepaling := strafbaar sr!"127" 0 (gevangenisOfBoete (maand 6) .derde)

/-- Art. 128: opzettelijk onder een andere naam stemmen. -/
@[artikel "128"]
def art128 : Strafbepaling := strafbaar sr!"128" 0 (gevangenisOfBoete (jaar 1) .derde)

/-- Art. 129: een gehouden stemming verijdelen of de uitslag door bedrog veranderen. -/
@[artikel "129"]
def art129 : Strafbepaling := strafbaar sr!"129" 0 (gevangenisOfBoete (jaar 1 + maand 6) .vierde)

/-- Wat iemand bij een verkiezing doet (art. 125–129). -/
@[artikel "125", artikel "126", artikel "127", artikel "128", artikel "129"]
inductive Verkiezingsfeit where
  /-- Opzettelijk verhinderen dat iemand zijn of andermans kiesrecht vrij uitoefent. -/
  | verhinderen (geweldOfBedreiging : Bool)
  | omkopen (giftOfBelofte : Bool)
  | zichLatenOmkopen (giftOfBelofte : Bool)
  /-- Een bedrieglijke handeling met gevolg voor één stem. -/
  | stemOngeldigOfVerlegd
  | onderAndereNaamStemmen (opzet : Bool)
  | stemmingVerijdelen (opzet : Bool)
  /-- Een bedrieglijke handeling waardoor de uitslag anders wordt dan bij wettige stemmen. -/
  | uitslagVervalsen
  deriving DecidableEq, Repr

/-- Art. 125–129: welke bepaling geldt? Alleen bij een krachtens wettelijk voorschrift uitgeschreven verkiezing. -/
@[artikel "125", artikel "126" 1, artikel "126" 2, artikel "127", artikel "128", artikel "129"]
def Verkiezingsfeit.toepasselijk (wettelijkUitgeschreven : Bool) (f : Verkiezingsfeit) : Option Strafbepaling :=
  if wettelijkUitgeschreven then match f with
    | .verhinderen g => art125.als g
    | .omkopen g => art126_lid1.als g
    | .zichLatenOmkopen g => art126_lid2.als g
    | .stemOngeldigOfVerlegd => some art127
    | .onderAndereNaamStemmen o => art128.als o
    | .stemmingVerijdelen o => art129.als o
    | .uitslagVervalsen => some art129
  else none

/-- **Verkiezingsfraude staat laag in de strafmaat.** Het zwaarste verkiezingsmisdrijf levert achttien maanden op; dwang
tegen één raadsvergadering negen jaar. Alle verkiezingsmisdrijven verjaren na zes jaar. -/
theorem verkiezingsfeiten_licht (w : Bool) (f : Verkiezingsfeit) (b : Strafbepaling) (h : f.toepasselijk w = some b) :
    b.gevangenis ≤ jaar 1 + maand 6 ∧ b.verjaring = some 6 := by
  have hh : b ∈ [art125, art126_lid1, art126_lid2, art127, art128, art129] := by
    cases w <;> cases f <;> simp_all [Verkiezingsfeit.toepasselijk, Strafbepaling.als]
  exact (by decide : ∀ b ∈ [art125, art126_lid1, art126_lid2, art127, art128, art129],
    b.gevangenis ≤ jaar 1 + maand 6 ∧ b.verjaring = some 6) b hh

/-- Art. 130 en 130b: ontzetting bij titel IV. -/
@[artikel "130" 1, artikel "130" 2, artikel "130b"]
def art130_bijkomend (a : Artikelnr) (terroristisch : Bool) : Bijkomend :=
  if srs!"121, 123".bevat a then { rechten := rechten1tot3 }
  else if srs!"122, 124, 129".bevat a || (terroristisch && srs!"123, 124".bevat a) then { rechten := [.kiesrecht] }
  else {}

/-- **Art. 130b voegt niets toe.** Voor art. 123 en 124 kan de rechter het kiesrecht ook zonder terroristisch oogmerk
ontnemen. -/
theorem art130b_overbodig (a : Artikelnr) : art130_bijkomend a true = art130_bijkomend a false := by
  unfold art130_bijkomend
  by_cases h1 : srs!"121, 123".bevat a = true
  · simp [h1]
  · by_cases h2 : srs!"122, 124, 129".bevat a = true
    · simp [h1, h2]
    · have h3 : srs!"123, 124".bevat a = false := by
        cases h : srs!"123, 124".bevat a with
        | false => rfl
        | true =>
          simp only [Opsomming.bevat, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at h h1 h2
          rcases h with h | h
          · exact absurd (Or.inr h) h1
          · exact absurd (Or.inr (Or.inl h)) h2
      simp [h1, h2, h3]

/-- Art. 130a: bij een terroristisch oogmerk wordt de straf van art. 123 en 124 met de helft verhoogd. -/
@[artikel "130a"]
def art130a (b : Strafbepaling) (o : Oogmerk) : Option Strafbepaling :=
  (strafbaar sr!"130a" 0 b.straf.helftHoger).als (o.terroristisch && [art123, art124].contains b)

/-- **Dwang tegen een Kamercommissie is nooit een terroristisch misdrijf.** Voor een kamervergadering (art. 121) wijst
art. 83 dat aan, en voor een gemeenteraad (art. 124) verhoogt art. 130a de straf. Art. 121a noemen zij niet, hoewel daar
dezelfde straf op staat als op art. 124. Ook ontzetting van het kiesrecht ontbreekt. -/
theorem art121a_nietTerroristisch (o : Oogmerk) :
    terroristischMisdrijf art121a.plaats o = false ∧ art130a art121a o = none ∧ art130_bijkomend sr!"121a" true = {} ∧
      art121a.straf = art124.straf := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · simp [terroristischMisdrijf, show art83_1 art121a.plaats = false by decide,
      show art83_2 art121a.plaats = false by decide, show art83_3 art121a.plaats = false by decide]
  · rw [art130a, show [art123, art124].contains art121a = false by decide, Bool.and_false]; rfl

/-! ## Alle strafbepalingen van titel I–IV -/

/-- De strafbepalingen van titel I. -/
def titelI : List Strafbepaling :=
  [art92, art93, art94, art95, art95a, art96_lid1, art96_lid2, art97_lid1, art97_lid2, art97a, art97b, art98_lid1, art98_lid2,
   art98a_lid1, art98a_lid2, art98a_lid3, art98b, art98c, art98d_lid1, art98d_lid2, art98d_lid3, art99, art100_onder1, art100_onder2, art101, art102, art103, art104,
   art105_lid1, art105_lid2]

/-- De strafbepalingen van titel II. -/
def titelII : List Strafbepaling := [art108_lid1, art108_lid2, art109, art110, art114b_lid1, art114b_lid2]

/-- De strafbepalingen van titel III. -/
def titelIII : List Strafbepaling :=
  [art115_lid1, art115_lid2, art116, art117_lid1, art117_lid2, art117a, art117b, art120b_lid1, art120b_lid2]

/-- De strafbepalingen van titel IV. -/
def titelIV : List Strafbepaling :=
  [art121, art121a, art122_lid1, art122_lid2, art123, art123a, art124, art124a, art125, art126_lid1, art126_lid2, art127,
   art128, art129]

/-- **Voorbereiden kan op twee manieren strafbaar zijn.** Op elk misdrijf waarvoor art. 96 lid 2 een eigen regeling geeft,
staat ook genoeg straf voor de algemene regeling van art. 46. Die leidt tot hoogstens vijftien jaar, de eigen regeling
tot tien. -/
theorem voorbereiding_dubbel :
    ([art92, art93, art94, art95, art95a].all fun b => b.voorbereidingStrafbaar &&
      (art46_maxima b.straf).gevangenisstraf == some (jaar 15)) = true ∧ art96_lid2.gevangenis = jaar 10 := by decide

end Wetgeving.WetboekVanStrafrecht
