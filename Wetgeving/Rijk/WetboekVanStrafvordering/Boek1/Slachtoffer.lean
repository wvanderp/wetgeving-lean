import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Artikelnummer
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 1, titel IIIA: het slachtoffer (art. 51a–51h)

Bron: BWBR0001903, toestand van 1 juli 2026.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (Artikelnr)

/-! ## Art. 51a: begrippen -/

/-- De band met het slachtoffer (art. 51a lid 1 onder b). -/
@[artikel "51a" 1]
inductive Verwantschap where
  | echtgenoot | geregistreerdPartner | anderLevensgezel
  | rechteLijn
  /-- Bloedverwant in de zijlijn, met de graad. -/
  | zijlijn (graad : Nat)
  /-- Van het slachtoffer afhankelijk. -/
  | afhankelijk
  | geen
  deriving DecidableEq, Repr

/-- Art. 51a lid 1 onder b: is dit een familielid? Tot en met de vierde graad in de zijlijn: ook een neef of nicht. -/
@[artikel "51a" 1]
def Verwantschap.familielid : Verwantschap → Bool
  | .geen => false
  | .zijlijn g => decide (g ≤ 4)
  | _ => true

/-- Hoe iemand of iets door een strafbaar feit is geraakt (art. 51a lid 1 onder a). -/
@[artikel "51a" 1]
inductive Getroffene where
  /-- 1°: schade of ander nadeel als rechtstreeks gevolg, ook van een rechtspersoon. -/
  | benadeeld (rechtstreeksGevolg : Bool)
  /-- 2°: familielid van iemand wiens overlijden rechtstreeks door het feit is veroorzaakt. -/
  | familieVanOverledene (v : Verwantschap) (rechtstreeksGevolg : Bool)
  deriving DecidableEq, Repr

/-- Art. 51a lid 1 onder a: slachtoffer in de zin van de titel. Ook een nabestaande is dat; het aantal familieleden kan een
algemene maatregel van bestuur beperken (lid 2). -/
@[artikel "51a" 1, artikel "51a" 2]
def Getroffene.slachtoffer : Getroffene → Bool
  | .benadeeld r => r
  | .familieVanOverledene v r => v.familielid && r

/-- Art. 51a lid 1 onder c: minderjarig is wie jonger dan achttien is. -/
@[artikel "51a" 1]
def art51a_minderjarig (leeftijd : Nat) : Bool := decide (leeftijd < 18)

/-- Art. 51a lid 1 onder d: herstelrecht vergt vrijwillige instemming van slachtoffer en verdachte (of veroordeelde) en een
onpartijdige derde. -/
@[artikel "51a" 1]
def art51a_herstelrecht (slachtofferStemtIn verdachteStemtIn onpartijdigeDerde : Bool) : Bool :=
  slachtofferStemtIn && verdachteStemtIn && onpartijdigeDerde

/-! ## Art. 51aa–51ac: bejegening en informatie -/

/-- Zorgplichten jegens het slachtoffer (art. 51aa en 51ab). -/
@[artikel "51aa" 1, artikel "51aa" 2, artikel "51ab" 1]
inductive Zorgplicht where
  /-- Art. 51aa lid 1 -/ | correcteBejegening
  /-- Art. 51aa lid 2 -/ | verwijzingSlachtofferhulp
  /-- Art. 51ab: bij het eerste contact onverwijld informatie over zijn rechten. -/ | informatieEersteContact
  deriving DecidableEq, Repr

/-- Art. 51aa en 51ab: rust de plicht ook op een opsporingsambtenaar? De correcte bejegening is opgedragen aan de officier. De
nadere regels, zoals de individuele beoordeling, staan bij algemene maatregel van bestuur (art. 51aa lid 3–5). -/
@[artikel "51aa" 1, artikel "51aa" 2, artikel "51aa" 3, artikel "51aa" 4, artikel "51aa" 5, artikel "51ab" 1, artikel "51ab" 2]
def Zorgplicht.ookOpsporingsambtenaar : Zorgplicht → Bool
  | .correcteBejegening => false
  | _ => true

/-- De informatie van art. 51ac lid 1 onder a–k. -/
@[artikel "51ac" 1]
inductive Zaaksinformatie where
  /-- a -/ | geenOpsporingsonderzoek
  /-- b -/ | nietVervolgen
  /-- c -/ | inzendenProcesverbaal
  /-- d -/ | aanvangVervolging
  /-- e -/ | aardTenlastelegging
  /-- f -/ | terechtzitting
  /-- g -/ | einduitspraak
  /-- h -/ | hogerBeroep
  /-- i -/ | zorgmachtiging
  /-- j -/ | invrijheidstellingEnSchadevergoedingsmaatregel
  /-- k -/ | tenuitvoerleggingStrafbeschikking
  deriving DecidableEq, Repr

def alleZaaksinformatie : List Zaaksinformatie :=
  [.geenOpsporingsonderzoek, .nietVervolgen, .inzendenProcesverbaal, .aanvangVervolging, .aardTenlastelegging, .terechtzitting,
    .einduitspraak, .hogerBeroep, .zorgmachtiging, .invrijheidstellingEnSchadevergoedingsmaatregel, .tenuitvoerleggingStrafbeschikking]

/-- Wie het slachtoffer inlicht (art. 51ac lid 2, 4 en 5). -/
@[artikel "51ac" 2]
inductive Inlichter where
  | politie | officier | minister
  deriving DecidableEq, Repr

/-- Art. 51ac lid 2: de politie meldt dat van opsporing wordt afgezien (a), de officier de stappen in de vervolging (b–f en h), en de minister sinds 1 juli
2025 de uitkomst en de uitvoering (g, i, j en k). -/
@[artikel "51ac" 2]
def Zaaksinformatie.inlichter : Zaaksinformatie → Inlichter
  | .geenOpsporingsonderzoek => .politie
  | .einduitspraak | .zorgmachtiging | .invrijheidstellingEnSchadevergoedingsmaatregel | .tenuitvoerleggingStrafbeschikking => .minister
  | _ => .officier

/-- **Van de uitspraak hoort het slachtoffer van de minister, van het hoger beroep daartegen van de officier.** Bij een strafbeschikking is het net zo:
de officier meldt dat zij er is (onder d), de minister dat zij wordt uitgevoerd (onder k). -/
theorem art51ac_tweeLoketten : Zaaksinformatie.einduitspraak.inlichter = .minister ∧ Zaaksinformatie.hogerBeroep.inlichter = .officier ∧
    Zaaksinformatie.aanvangVervolging.inlichter = .officier ∧ Zaaksinformatie.tenuitvoerleggingStrafbeschikking.inlichter = .minister := by decide

/-- De politie meldt één ding, de officier zes en de minister vier. -/
theorem art51ac_verdeling : ([Inlichter.politie, .officier, .minister].map fun w =>
    (alleZaaksinformatie.filter (·.inlichter == w)).length) = [1, 6, 4] := by decide

/-- Art. 51ac lid 3: moet de (samengevatte) motivering erbij? Alleen bij niet opsporen en niet vervolgen, zodat het slachtoffer
over beklag (art. 12) kan beslissen. -/
@[artikel "51ac" 3]
def Zaaksinformatie.metMotivering (i : Zaaksinformatie) : Bool := i == .geenOpsporingsonderzoek || i == .nietVervolgen

/-- Art. 51ac lid 2: krijgt het slachtoffer de mededeling? Alleen op verzoek; dat hij het recht heeft, hoort hij uit zichzelf
(lid 1). -/
@[artikel "51ac" 1, artikel "51ac" 2, artikel "51ac" 7, artikel "51ac" 8]
def art51ac_mededeling (verzocht : Bool) (_i : Zaaksinformatie) : Bool := verzocht

/-- Art. 51ac lid 4–6: bericht van de minister over invrijheidstelling, ontsnapping en beschermende maatregelen. Het blijft geheel achterwege als
de verdachte daardoor een aanwijsbaar risico op schade loopt. -/
@[artikel "51ac" 4, artikel "51ac" 5, artikel "51ac" 6]
def art51ac_berichtVrijlating (verzocht risicoVoorVerdachte : Bool) : Bool := verzocht && !risicoVoorVerdachte

/-! ## Art. 51b–51d: stukken, bijstand en vertaling -/

/-- Hoever de zaak is, voor de vraag bij wie het slachtoffer moet zijn. -/
inductive Slachtofferfase where
  | voorbereidendOnderzoek | terechtzitting | naSluitingOnderzoek | tenuitvoerlegging
  deriving DecidableEq, Repr

/-- De instantie die op een verzoek van het slachtoffer beslist. -/
inductive Slachtofferinstantie where
  | officier | gerechtFeitelijkeAanleg | ministerRechtsbescherming
  deriving DecidableEq, Repr

/-- Art. 51b lid 1: wie toestemming geeft om processtukken in te zien. -/
@[artikel "51b" 1]
def art51b_toestemming : Slachtofferfase → Slachtofferinstantie
  | .terechtzitting => .gerechtFeitelijkeAanleg
  | _ => .officier

/-- Art. 51b lid 1, 3, 4 en 6: krijgt het slachtoffer inzage? De officier kan weigeren als het geen processtuk is of een belang van
art. 187d lid 1 zich verzet, maar alleen met een machtiging van de rechter-commissaris. -/
@[artikel "51b" 1, artikel "51b" 2, artikel "51b" 3, artikel "51b" 4, artikel "51b" 5, artikel "51b" 6]
def art51b_inzage (verzocht vanBelang weigeringsgrond machtiging : Bool) : Bool :=
  verzocht && vanBelang && !(weigeringsgrond && machtiging)

/-- **Voor weigering aan het slachtoffer is een rechter nodig, voor weigering aan de verdachte niet altijd.** Zonder machtiging gaat
inzage door. -/
theorem art51b_zonderMachtiging (g : Bool) : art51b_inzage true true g false = true := by cases g <;> rfl

/-- Wie het slachtoffer bijstaat of vertegenwoordigt (art. 51c). -/
@[artikel "51c"]
inductive Slachtofferbijstand where
  | advocaat (verklaartGevolmachtigd : Bool)
  | wettelijkVertegenwoordiger
  | persoonNaarKeuze (bijzondereSchriftelijkeVolmacht : Bool)
  deriving DecidableEq, Repr

/-- Art. 51c lid 4: kan deze persoon als bijstand worden geweigerd (gemotiveerd, in het belang van het onderzoek of van het
slachtoffer)? Een advocaat nooit. -/
@[artikel "51c" 4]
def Slachtofferbijstand.weigerbaar : Slachtofferbijstand → Bool
  | .advocaat _ => false
  | _ => true

/-- Art. 51c lid 1–6: mag hij bijstaan? Bijstand kan in het onderzoek en op de zitting; ook door een tolk (lid 5). -/
@[artikel "51c" 1, artikel "51c" 2, artikel "51c" 5, artikel "51c" 6]
def Slachtofferbijstand.magBijstaan (b : Slachtofferbijstand) (geweigerd : Bool) : Bool := !(b.weigerbaar && geweigerd)

/-- Art. 51c lid 3: mag hij het slachtoffer op de terechtzitting vertegenwoordigen? -/
@[artikel "51c" 3]
def Slachtofferbijstand.magVertegenwoordigen (geweigerd : Bool) : Slachtofferbijstand → Bool
  | .advocaat verklaart => verklaart
  | .wettelijkVertegenwoordiger => !geweigerd
  | .persoonNaarKeuze volmacht => volmacht && !geweigerd

/-- Art. 51ca lid 5: tot wie een vertaalverzoek is gericht. -/
@[artikel "51ca" 5]
def art51ca_gerichtAan : Slachtofferfase → Slachtofferinstantie
  | .voorbereidendOnderzoek | .naSluitingOnderzoek => .officier
  | .terechtzitting => .gerechtFeitelijkeAanleg
  | .tenuitvoerlegging => .ministerRechtsbescherming

/-- Art. 51ca lid 6–8: de laatste dag voor bezwaar bij de rechter-commissaris. Tegen een afwijzing door het gerecht staat geen
bezwaar open; die wordt alleen op verzoek schriftelijk meegedeeld. -/
@[artikel "51ca" 6, artikel "51ca" 7, artikel "51ca" 8]
def art51ca_bezwaarTot (i : Slachtofferinstantie) (mededeling : Dag) : Option Dag :=
  match i with
  | .gerechtFeitelijkeAanleg => none
  | _ => some (uitersteDag mededeling 14)

/-- Art. 51ca lid 2: welke informatie een vertaling op verzoek ten minste omvat (onder a, b, d, f en g). -/
@[artikel "51ca" 1, artikel "51ca" 2]
def art51ca_vertaling : Zaaksinformatie → Bool
  | .geenOpsporingsonderzoek | .nietVervolgen | .aanvangVervolging | .terechtzitting | .einduitspraak => true
  | _ => false

/-- **Waarvan de verdachte wordt beschuldigd, hoeft niet te worden vertaald.** De aard van de tenlastelegging (onder e) ontbreekt in
lid 2. -/
theorem art51ca_zonderTenlastelegging : art51ca_vertaling .aardTenlastelegging = false := rfl

/-- Art. 51ca lid 3, 4 en 9: voldoet een verzoek om vertaling? Schriftelijk, omschreven en gemotiveerd, voor stukken die nodig zijn
om rechten uit te oefenen. Bij uitzondering volstaat een mondelinge vertaling of samenvatting, als het proces eerlijk blijft. Een
verzoek om alleen een tolk (lid 3 onder b) hoeft niet schriftelijk. -/
@[artikel "51ca" 3, artikel "51ca" 4, artikel "51ca" 9, artikel "51ca" 10]
def art51ca_verzoekVoldoet (alleenTolk noodzakelijk schriftelijk omschreven gemotiveerd : Bool) : Bool :=
  noodzakelijk && (alleenTolk || (schriftelijk && omschreven && gemotiveerd))

/-- Art. 51d: de rechten van art. 51a–51ca gelden ook voor de personen van art. 51f lid 2, behalve de individuele beoordeling van
art. 51aa lid 3 onder b. -/
@[artikel "51d"]
def art51d_geldt (persoon51f_lid2 individueleBeoordeling : Bool) : Bool := persoon51f_lid2 && !individueleBeoordeling

/-! ## Art. 51e: het spreekrecht -/

/-- Art. 51e lid 1: bij welke misdrijven met minder dan acht jaar toch spreekrecht bestaat. Art. 285ba lid 1 en 3 staan er sinds 1 januari 2027 bij (Stb. 2026, 294, art. II). -/
@[artikel "51e" 1]
def art51e_genoemd (artikel : Artikelnr) (lid : Nat) : Bool :=
  srs!"240, 242, 252, 285, 285b, 306 t/m 308, 318, 372".bevat artikel || (srs!"241, 245".bevat artikel && lid == 1) ||
    (srs!"300, 301".bevat artikel && (lid == 2 || lid == 3)) || (artikel == sr!"285ba" && (lid == 1 || lid == 3))

/-- Art. 51e lid 1: bestaat bij dit misdrijf spreekrecht? `art6WVW`: overtreding van art. 6 Wegenverkeerswet 1994. -/
@[artikel "51e" 1]
def art51e_misdrijf (f : Feit) (plaats : Option (Artikelnr × Nat)) (art6WVW : Bool := false) : Bool :=
  f.soort == .misdrijf && (f.jarenOfMeer 8 || art6WVW || plaats.any fun p => art51e_genoemd p.1 p.2)

vereist Wegenverkeerswet1994 art "6" voor art51e_misdrijf omdat "spreekrecht bij een verkeersongeval door schuld"

/-- **Eenvoudige mishandeling geeft geen spreekrecht, mishandeling met zwaar letsel wel.** Belaging (art. 285b) ook, inbraak
(art. 311, zes jaar) niet. -/
example : art51e_genoemd sr!"300" 1 = false ∧ art51e_genoemd sr!"300" 2 = true ∧ art51e_genoemd sr!"285b" 1 = true ∧
    art51e_genoemd sr!"311" 1 = false := by decide

/-- **Het slachtoffer van een conversiebehandeling mag spreken, behalve als de behandelaar er een gewoonte van maakt.** Lid 5 van art. 285ba Sr staat niet in de lijst, en er staat twee jaar op. -/
theorem art51e_conversie : [1, 2, 3, 4, 5].map (art51e_genoemd sr!"285ba") = [true, false, true, false, false] := by decide

/-- **Het slachtoffer van grooming of wraakporno mag niet spreken, dat van aanranding wel.** Art. 51e noemt art. 251 en 254ba Sr niet, en daar staat
minder dan acht jaar op. -/
theorem art51e_seksueleMisdrijven : ([sr!"240", sr!"241", sr!"242", sr!"245", sr!"252"].all (art51e_genoemd · 1)) = true ∧
    ([sr!"251", sr!"253", sr!"254b", sr!"254ba"].any (art51e_genoemd · 1)) = false := by decide

/-- Wie namens of naast het slachtoffer wil spreken (art. 51e lid 2–8). -/
@[artikel "51e"]
inductive Spreker where
  /-- Lid 2 en 6: het slachtoffer zelf. `waardeertBelangen`: jonger dan twaalf, maar in staat zijn belangen te waarderen. -/
  | slachtoffer (leeftijd : Nat) (waardeertBelangen : Bool)
  /-- Lid 3: ouder van een minderjarig slachtoffer met een nauwe band, of verzorger in het gezin met een nauwe persoonlijke
  betrekking. -/
  | ouderOfVerzorger (nauweBand : Bool)
  /-- Een nabestaande (art. 51a lid 1 onder a, 2°). -/
  | nabestaande (v : Verwantschap)
  /-- Lid 4: verzorgde de overledene of hoorde tot diens gezin, met een nauwe persoonlijke betrekking. -/
  | gezinVanOverledene (nauweBetrekking : Bool)
  /-- Lid 7: wettelijk vertegenwoordiger van een slachtoffer onder de twaalf. -/
  | wettelijkVertegenwoordiger (leeftijdSlachtoffer : Nat)
  /-- Lid 8: levensgezel of familielid van een slachtoffer dat feitelijk niet kan spreken. -/
  | namensOnmachtige (v : Verwantschap)
  deriving DecidableEq, Repr

/-- Art. 51e lid 2–4 en 6–8: mag deze persoon spreken? De voorzitter kan het spreekrecht van ouders, verzorgers,
vertegenwoordigers en gezinsleden beperken of ontzeggen wegens strijd met het belang van het slachtoffer (`ontzegd`). -/
@[artikel "51e" 2, artikel "51e" 3, artikel "51e" 4, artikel "51e" 6, artikel "51e" 7, artikel "51e" 8]
def Spreker.gerechtigd (ontzegd : Bool) : Spreker → Bool
  | .slachtoffer l waardeert => decide (12 ≤ l) || waardeert
  | .ouderOfVerzorger nauw => nauw && !ontzegd
  | .nabestaande v => v.familielid
  | .gezinVanOverledene nauw => nauw && !ontzegd
  | .wettelijkVertegenwoordiger l => decide (l < 12) && !ontzegd
  | .namensOnmachtige v => v.familielid

/-- Het slachtoffer zelf kan de voorzitter het spreekrecht niet ontnemen. -/
theorem art51e_slachtofferNietTeOntzeggen (l : Nat) (w : Bool) :
    (Spreker.slachtoffer l w).gerechtigd true = (Spreker.slachtoffer l w).gerechtigd false := rfl

/-- Art. 51e lid 5: hoeveel nabestaanden spreken. Zijn er meer dan drie en worden zij het niet eens, dan kiest de voorzitter er
drie; een levensgezel die daar niet bij hoort, mag altijd ook spreken. -/
@[artikel "51e" 5]
def art51e_aantalSprekers (aangemeld : Nat) (onderlingEens levensgezelBuitenKeuze : Bool) : Nat :=
  if aangemeld ≤ 3 || onderlingEens then aangemeld else if levensgezelBuitenKeuze then 4 else 3

/-! ## Art. 51f–51h: de benadeelde partij en bemiddeling -/

/-- Wie een vordering tot schadevergoeding in het strafproces kan brengen (art. 51f). -/
@[artikel "51f" 1, artikel "51f" 2]
inductive Voeger where
  /-- Lid 1: zelf rechtstreeks schade geleden. -/
  | rechtstreeksBenadeelde
  /-- Lid 2: erfgenaam, voor de vordering die hij onder algemene titel kreeg. -/
  | erfgenaam
  /-- Lid 2: persoon van art. 6:108 lid 1–4 BW (levensonderhoud, begrafenis, affectieschade bij overlijden). -/
  | nabestaande6_108
  /-- Lid 2: persoon van art. 6:107 lid 1 onder a en b BW (kosten en affectieschade bij letsel). -/
  | naaste6_107
  | ander
  deriving DecidableEq, Repr

/-- Wat het feit de rechtstreeks benadeelde aandeed. -/
inductive Gevolg where
  | overleden | letsel | andereSchade
  deriving DecidableEq, Repr

/-- **Koppelpunt art. 36f Sr.** Art. 51f lid 2: anderen dan de rechtstreeks benadeelde die zich kunnen voegen. -/
@[artikel "51f" 2]
def Voeger.namensGetroffene (g : Gevolg) : Voeger → Bool
  | .erfgenaam | .nabestaande6_108 => g == .overleden
  | .naaste6_107 => g == .letsel
  | _ => false

vereist BurgerlijkWetboek art "6:108" voor Voeger.namensGetroffene omdat "vorderingen na overlijden"
vereist BurgerlijkWetboek art "6:107" lid 1 voor Voeger.namensGetroffene omdat "vorderingen van naasten bij letsel"

/-- Art. 51f lid 1–3: kan hij zich voegen? Ook voor een deel van de vordering. -/
@[artikel "51f" 1, artikel "51f" 2, artikel "51f" 3]
def Voeger.kanZichVoegen (v : Voeger) (g : Gevolg) : Bool := v == .rechtstreeksBenadeelde || v.namensGetroffene g

/-- **Niemand kan zich voor een naaste voegen als er alleen zaakschade is.** -/
theorem art51f_zaakschade (v : Voeger) (h : v.kanZichVoegen .andereSchade = true) : v = .rechtstreeksBenadeelde := by
  cases v <;> simp_all [Voeger.kanZichVoegen, Voeger.namensGetroffene]

/-- Art. 51f lid 4: wie in een burgerlijk geding bijstand of vertegenwoordiging nodig heeft, heeft die ook hier nodig, maar zonder
machtiging van de kantonrechter (art. 1:349 BW). Voor de verdachte gelden die regels niet. -/
@[artikel "51f" 4]
def art51f_vertegenwoordigingNodig (benadeeldePartij nodigInBurgerlijkGeding : Bool) : Bool :=
  benadeeldePartij && nodigInBurgerlijkGeding

/-- Art. 51f lid 5: de officier meldt de benadeelde partij zo spoedig mogelijk de vervolging (schriftelijk) en het tijdstip van de
zitting. -/
@[artikel "51f" 5]
def art51f_mededelingen (vervolging zitting : Bool) : Nat := vervolging.toNat + zitting.toNat

/-- Een voeging (art. 51g). -/
@[artikel "51g"]
structure Voeging where
  /-- Inhoud van de vordering en de gronden. -/
  inhoudEnGronden : Bool
  /-- Lid 1: vóór de zitting bij de officier, op het vastgestelde formulier of via de elektronische voorziening. -/
  voorZittingOpFormulier : Bool := false
  /-- Lid 3: op de zitting bij de rechter, ook mondeling, vóór het requisitoir (art. 311). -/
  opZittingVoorRequisitoir : Bool := false
  deriving DecidableEq, Repr

/-- Art. 51g lid 1–3: is de voeging op tijd en in de juiste vorm? De officier meldt haar aan de verdachte. -/
@[artikel "51g" 1, artikel "51g" 2, artikel "51g" 3]
def Voeging.geldig (v : Voeging) : Bool := v.inhoudEnGronden && (v.voorZittingOpFormulier || v.opZittingVoorRequisitoir)

/-- Art. 51g lid 4: tegen wie de vordering is gericht. Voor een kind onder de veertien zijn dat de ouders of voogd, als de gedraging
een doen is dat zonder zijn leeftijd als onrechtmatige daad zou gelden (vergelijk art. 6:169 BW). -/
@[artikel "51g" 4]
def art51g_tegenOuders (leeftijdVerdachte : Nat) (alsDoenTeBeschouwen toerekenbaarZonderLeeftijd : Bool) : Bool :=
  decide (leeftijdVerdachte < 14) && alsDoenTeBeschouwen && toerekenbaarZonderLeeftijd

/-- Art. 51h: bemiddeling. Het openbaar ministerie bevordert die alleen met instemming van het slachtoffer (lid 3). -/
@[artikel "51h" 1, artikel "51h" 3, artikel "51h" 4]
def art51h_bevorderen (slachtofferStemtIn : Bool) : Bool := slachtofferStemtIn

/-- Art. 51h lid 2: een bemiddelingsovereenkomst weegt mee als de rechter "een straf en maatregel" oplegt. Gelezen als: een straf
of maatregel. Naar de letter zou zij alleen tellen als beide worden opgelegd. -/
@[artikel "51h" 2]
def art51h_rekeningHouden (overeenkomst straf maatregel : Bool) : Bool := overeenkomst && (straf || maatregel)

end Wetgeving.WetboekVanStrafvordering
