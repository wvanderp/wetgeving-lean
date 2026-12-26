import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.OpsporingGemeenschappelijk
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Verdachte
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Vervolging
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Procesverbaal

/-!
# Wetboek van Strafvordering, Boek 2, titel I, eerste tot en met derde afdeling: het opsporingsonderzoek (art. 140–159)

Bron: BWBR0001903, toestand van 1 juli 2026.

Art. 141 en 142 staan in `Boek1/Opsporingsambtenaren.lean`, het DNA-onderzoek (art. 151a–151i) in `Boek2/DnaOnderzoek.lean`, het
proces-verbaal (art. 152 en 153) in `Boek2/Procesverbaal.lean`.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-! ## Algemene bepalingen -/

/-- Art. 140: het College van procureurs-generaal waakt voor de opsporing van feiten waarvan rechtbanken en gerechtshoven kennisnemen, en beveelt
daartoe de hoofden van de parketten. -/
@[artikel "140"]
def art140_waakt (g : Gerecht) : Bool := art8_collegeWaakt g

/-- Art. 140a: stemt het College vooraf schriftelijk in? Nodig voor doorlaten (art. 126ff) en voor burgerinfiltratie (art. 126w, 126x en
126zu), ook bij wijziging en verlenging. -/
@[artikel "140a"]
def art140a_instemmingNodig (doorlaten : Bool) (burger : Option Opsporingsbevoegdheid) : Bool := doorlaten || burger == some .infiltratie

/-- **De rem op de burgerinfiltrant zit niet bij de rechter maar bij het College.** Voor een ambtenaar die infiltreert is ook die instemming niet
nodig. -/
theorem art140a_burgerinfiltrant : art140a_instemmingNodig false (some .infiltratie) = true ∧
    art140a_instemmingNodig false (some .pseudokoop) = false ∧ art140a_instemmingNodig false none = false := by decide

/-- Art. 146 lid 1: het gebied: dat van de aanstelling, of waar de Politiewet 2012 ook daarbuiten optreden toelaat. Hij kan de politie en de
marechaussee om hulp vragen (lid 2). -/
@[artikel "146" 1, artikel "146" 2]
def art146_bevoegdGebied (binnenAanstelling volgensPolitiewet : Bool) : Bool := binnenAanstelling || volgensPolitiewet

/-- Wie hulpofficier van justitie kan zijn (art. 146a). -/
@[artikel "146a"]
inductive Hulpofficiersgrond where
  /-- a: politie, aangesteld voor de politietaak. -/
  | politie (a : Politiewet2012.Aanstelling) (aangewezen : Bool)
  /-- b: officier van de marechaussee. -/
  | officierMarechaussee
  /-- c: onderofficier van de marechaussee. -/
  | onderofficierMarechaussee (aangewezen : Bool)
  /-- d: bijzondere opsporingsdienst of boa. -/
  | bijzonder (aangewezen : Bool)
  deriving DecidableEq, Repr

/-- Art. 146a: is deze persoon hulpofficier? Alleen de officier van de marechaussee is het zonder aanwijzing. -/
@[artikel "146a"]
def Hulpofficiersgrond.hulpofficier : Hulpofficiersgrond → Bool
  | .politie a aangewezen => Politiewet2012.art2_voorPolitietaak a && aangewezen
  | .officierMarechaussee => true
  | .onderofficierMarechaussee aangewezen | .bijzonder aangewezen => aangewezen

/-- Art. 147: opdrachten aan de reclassering; bij de uitvoering wordt de identiteit van de verdachte vastgesteld, behalve in een inrichting. -/
@[artikel "147" 1, artikel "147" 2]
def art147_identiteitVaststellen (inInrichting : Bool) : Bool := !inInrichting

/-! ## De officier van justitie -/

/-- Het parket van de officier (art. 148–148ba). -/
@[artikel "148" 1, artikel "148a" 1, artikel "148b" 1, artikel "148ba" 1]
inductive Officiersparket where
  /-- Bij een rechtbank (arrondissement). -/
  | arrondissement
  /-- Landelijk parket (art. 9 lid 2). -/
  | landelijk
  /-- Functioneel parket (art. 9 lid 3). -/
  | functioneel
  /-- Parket Centrale Verwerking Openbaar Ministerie (art. 9 lid 4). -/
  | centraleVerwerking
  deriving DecidableEq, Repr

/-- Art. 148 lid 1 en 148a–148ba lid 1: met de opsporing van welk feit is hij belast? De officier bij een arrondissementsparket: wat zijn
rechtbank berecht, en binnen haar gebied ook wat andere rechtbanken berechten. De anderen: de feiten van hun parket (art. 9). -/
@[artikel "148" 1, artikel "148a" 1, artikel "148b" 1, artikel "148ba" 1]
def Officiersparket.belast (p : Officiersparket) (eigenRechtbankBevoegd feitBinnenGebied feitVanParket : Bool) : Bool :=
  if p == .arrondissement then eigenRechtbankBevoegd || feitBinnenGebied else feitVanParket

/-- Art. 148 lid 2 en 3 (en 148a–148ba lid 2): hij beveelt de andere opsporingsambtenaren; spoort hij zelf op, dan maakt hij proces-verbaal op zijn
ambtseed. -/
@[artikel "148" 2, artikel "148" 3, artikel "148a" 2, artikel "148b" 2, artikel "148ba" 2]
def art148_zelfProcesverbaal (persoonlijkOpgespoord : Bool) : Bool := persoonlijkOpgespoord

/-- Art. 148c: hulp aan de advocaat-generaal, op diens verzoek, in hoger beroep. -/
@[artikel "148c"]
def art148c_bijstand (verzoek inHogerBeroep : Bool) : Bool := verzoek && inHogerBeroep

/-- Art. 149: wie met de vervolging is belast en van een strafbaar feit hoort, stelt het nodige onderzoek in. -/
@[artikel "149"]
def art149_onderzoeken (kennisVanFeit belastMetVervolging : Bool) : Bool := kennisVanFeit && belastMetVervolging

/-- Een belang om een antwoord of stuk af te schermen (art. 187d lid 1). -/
@[artikel "187d" 1]
inductive Afschermingsbelang where
  /-- a: ernstige overlast voor de getuige of ernstige belemmering in zijn beroep. -/
  | overlastGetuige
  /-- b. -/ | zwaarwegendOpsporingsbelang
  /-- c. -/ | staatsveiligheid
  deriving DecidableEq, Repr

/-- Een stuk en zijn plaats in het dossier (art. 149a en 149b). -/
@[artikel "149a" 2, artikel "149b" 1]
structure Dossierstuk where
  /-- Art. 149a lid 2: het kan redelijkerwijs van belang zijn voor de beslissingen op de zitting. -/
  vanBelang : Bool
  /-- Art. 149b lid 1. -/
  afschermen : Option Afschermingsbelang := none
  machtigingRC : Bool := false
  deriving DecidableEq, Repr

/-- Art. 149a lid 1–2 en 149b lid 1: hoort het in het dossier? De officier stelt het samen; weglaten kan alleen met machtiging van de
rechter-commissaris. -/
@[artikel "149a" 1, artikel "149a" 2, artikel "149b" 1]
def Dossierstuk.processtuk (s : Dossierstuk) : Bool := s.vanBelang && !(s.afschermen.isSome && s.machtigingRC)

/-- **De verdediging kan altijd zien dát er iets ontbreekt.** Vordering, beschikking en proces-verbaal van het weglaten gaan wel in het dossier; het
stuk zelf wordt bewaard tot de zaak eindigt. -/
@[artikel "149b" 1, artikel "149b" 2, artikel "149b" 3]
def Dossierstuk.spoorInDossier (s : Dossierstuk) : Bool := s.vanBelang

theorem art149b_spoor (s : Dossierstuk) (h : s.vanBelang = true) : (s.processtuk || s.spoorInDossier) = true := by
  simp [Dossierstuk.spoorInDossier, h]

/-- Art. 149a lid 3: moet een gegeven over het slachtoffer uit het stuk worden gelaten? Sinds 1 juli 2025, in gevallen die een algemene maatregel van
bestuur aanwijst, tenzij de rechter het redelijkerwijs voor zijn beslissing nodig kan hebben. -/
@[artikel "149a" 3]
def art149a_onvermeld (aangewezenGeval : Bool) (gegeven : Dossierstuk) : Bool := aangewezenGeval && !gegeven.vanBelang

/-- **Privacy van het slachtoffer gaat nooit ten koste van het dossier**: wat voor de beslissing van belang is, blijft erin. Voor weglaten is dan een
machtiging van de rechter-commissaris nodig (art. 149b). -/
theorem art149a_belangGaatVoor (a : Bool) (s : Dossierstuk) (h : s.vanBelang = true) (m : s.machtigingRC = false) :
    art149a_onvermeld a s = false ∧ s.processtuk = true := by simp [art149a_onvermeld, Dossierstuk.processtuk, h, m]

/-- Art. 149a lid 6: de maatregel van lid 3 wordt niet eerder voorgedragen dan vier weken nadat het ontwerp aan beide Kamers is overgelegd. -/
@[artikel "149a" 6]
def art149a_voordrachtVanaf (overgelegd : Dag) : Dag := overgelegd + 28

/-- Art. 149a lid 4 en 5: van een elektronisch stuk moet elke wijziging zijn vast te stellen; de inrichting regelt een algemene maatregel van
bestuur. -/
@[artikel "149a" 4, artikel "149a" 5]
def art149a_integer (wijzigingenVaststelbaar : Bool) : Bool := wijzigingenVaststelbaar

/-! ## Deskundigen in het opsporingsonderzoek (art. 150–150c) -/

/-- Art. 150: wie een geregistreerde deskundige mag benoemen: de officier, en voor technisch onderzoek de hulpofficier. -/
@[artikel "150" 1, artikel "150" 2]
def art150_magBenoemen (wie : Aanhouder) (technisch geregistreerd andersBepaald : Bool) : Bool :=
  geregistreerd && match wie with
    | .officier => true
    | .hulpofficier => technisch && !andersBepaald
    | _ => false

/-- Art. 150a lid 1, 2 en 4: krijgt de verdachte bericht van opdracht en uitslag? Uitstel zolang het onderzoek zich verzet, maar nooit van de uitslag
van een onderzoek dat hij zelf vroeg. -/
@[artikel "150a" 1, artikel "150a" 2, artikel "150a" 4]
def art150a_berichtUitslag (onderzoekVerzet opVerzoekVerdachte : Bool) : Bool := !onderzoekVerzet || opVerzoekVerdachte

/-- Art. 150a lid 3: een tegenonderzoek vragen kan tot twee weken na de kennisgeving van de uitslag, met redenen en een deskundige. -/
@[artikel "150a" 3]
def art150a_tegenonderzoekTot (kennisgeving : Dag) : Dag := uitersteDag kennisgeving 14

/-- Art. 150b: weigert de officier, dan kan de verdachte binnen twee weken naar de rechter-commissaris, die zo spoedig mogelijk beslist. -/
@[artikel "150b" 1, artikel "150b" 2, artikel "150b" 3]
def art150b_naarRCTot (kennisgevingWeigering : Dag) : Dag := uitersteDag kennisgevingWeigering 14

/-- Art. 150c: wie het tegenonderzoek gelast, benoemt de deskundige; die krijgt toegang tot materiaal en gegevens. Van de weigering door de
rechter-commissaris noemt de wet geen beroep. -/
@[artikel "150c" 1, artikel "150c" 2, artikel "150c" 3]
def art150c_toegang (tegenonderzoekGelast : Bool) : Bool := tegenonderzoekGelast

/-- Art. 151: schouwen: de officier en de hulpofficier mogen elke plaats betreden. Verdachte en raadsman horen het vooraf en mogen erbij zijn, als het
onderzoek dat niet verbiedt; de hulpofficier bericht ook de officier. -/
@[artikel "151" 1, artikel "151" 2, artikel "151" 3]
def art151_schouw (wie : Aanhouder) (onderzoekVerbiedt verdachteToegelaten : Bool) : Bool :=
  (wie == .officier || wie == .hulpofficier) && (onderzoekVerbiedt || verdachteToegelaten)

/-! ## Verslaglegging -/

/-- Art. 156 en 159: naar wie een proces-verbaal, aangifte of beslagen voorwerp onverwijld gaat; daarna wacht de ambtenaar op bevelen, tenzij het
onderzoek geen uitstel duldt (art. 159). -/
@[artikel "156" 1, artikel "156" 2, artikel "156" 3, artikel "159"]
def art156_naar (vanHulpofficier richtlijnOfBevel instemmingAchterwege : Bool) : Option Aanhouder :=
  if instemmingAchterwege then none
  else if vanHulpofficier || richtlijnOfBevel then some .officier
  else some .hulpofficier

/-- Art. 142 lid 4 en 5: een algemene maatregel van bestuur regelt akte, gebied, beëdiging, instructie, toezicht en beëindiging van boa's; besluiten
over categorieën staan in de Staatscourant. -/
@[artikel "142" 5]
def art142_lid5_staatscourant (aanwijzingCategorie uitbreidingLid3 : Bool) : Bool := aanwijzingCategorie || uitbreidingLid3

end Wetgeving.WetboekVanStrafvordering
