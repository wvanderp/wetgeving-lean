import Wetgeving.Europa.Dienstenrichtlijn.H01.Begrippen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Overeenkomst

/-!
# Burgerlijk Wetboek Boek 6: informatie van dienstverrichters en toegankelijke webwinkels (art. 6:230a–6:230fd)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Afdeling 2A zet art. 22 en 27 van de [Dienstenrichtlijn](../../../Europa/Dienstenrichtlijn/README.md) om, afdeling 2AB de Toegankelijkheidsrichtlijn (EU) 2019/882. De bijlagen van die laatste richtlijn zijn nog niet uitgewerkt; of een dienst daaraan voldoet, is hier
invoer.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Voor wie (art. 6:230a en 6:230b, aanhef) -/

/-- Een partij bij een dienst in de Europese zin (art. 6:230a). -/
@[artikel "6:230a"]
structure Dienstpartij where
  natuurlijkPersoon : Bool
  /-- Onderdaan van een lidstaat van de EU of de EER, of (alleen als afnemer) iemand met rechten uit Europese besluiten. -/
  onderdaanLidstaat : Bool := true
  rechtenUitUniebesluit : Bool := false
  /-- Een rechtspersoon in de zin van art. 48 van het Verdrag. -/
  rechtspersoonArt48 : Bool := false
  /-- In een lidstaat gevestigd. Bij een dienstverrichter telt dat ook voor een natuurlijke persoon, bij een afnemer alleen voor een rechtspersoon. -/
  gevestigdInLidstaat : Bool := true
  deriving DecidableEq, Repr

/-- Art. 6:230a: hij kan dienstverrichter zijn. "Die in een lidstaat is gevestigd" slaat op de natuurlijke persoon én de rechtspersoon, net als "die een dienst aanbiedt of verricht". -/
@[artikel "6:230a"]
def Dienstpartij.dienstverrichter (p : Dienstpartij) : Bool := (if p.natuurlijkPersoon then p.onderdaanLidstaat else p.rechtspersoonArt48) && p.gevestigdInLidstaat

/-- Art. 6:230a: hij kan afnemer zijn, al dan niet voor zijn beroep. -/
@[artikel "6:230a"]
def Dienstpartij.afnemer (p : Dienstpartij) : Bool := if p.natuurlijkPersoon then p.onderdaanLidstaat || p.rechtenUitUniebesluit else p.rechtspersoonArt48 && p.gevestigdInLidstaat

/-- Art. 6:230a en 6:230b, aanhef: geldt de informatieplicht voor deze activiteit? De richtlijn moet erop van toepassing zijn. -/
@[artikel "6:230a", artikel "6:230b"]
def art6_230b_geldt (a : Dienstenrichtlijn.Activiteit) (verrichter afnemer : Dienstpartij) : Bool := Dienstenrichtlijn.art2_vanToepassing a && verrichter.dienstverrichter && afnemer.afnemer

/-- **Een kapper moet zijn gegevens geven, een huisarts en een casino volgens deze afdeling niet**, want hun diensten vallen buiten de richtlijn. Ook een bedrijf dat de dienst afneemt heeft er recht op. -/
theorem art6_230b_kapper : let nl : Dienstpartij := { natuurlijkPersoon := true }
    art6_230b_geldt ⟨true, false, true, none⟩ nl nl = true ∧ art6_230b_geldt ⟨true, false, true, some .gezondheidszorg⟩ nl nl = false ∧ art6_230b_geldt ⟨true, false, true, some .gokactiviteit⟩ nl nl = false ∧
    art6_230b_geldt ⟨true, false, true, none⟩ nl { natuurlijkPersoon := false, rechtspersoonArt48 := true } = true := by decide

/-- **Een Nederlandse adviseur die alleen in Dubai is gevestigd, is geen dienstverrichter, maar kan wel afnemer zijn.** Voor een bedrijf telt de vestiging in beide rollen. -/
theorem art6_230a_vestiging : let dubai : Dienstpartij := { natuurlijkPersoon := true, gevestigdInLidstaat := false }; let bv : Dienstpartij := { natuurlijkPersoon := false, rechtspersoonArt48 := true }
    dubai.dienstverrichter = false ∧ dubai.afnemer = true ∧ art6_230b_geldt ⟨true, false, true, none⟩ dubai bv = false ∧ art6_230b_geldt ⟨true, false, true, none⟩ bv dubai = true ∧
    ({ bv with gevestigdInLidstaat := false }.dienstverrichter, { bv with gevestigdInLidstaat := false }.afnemer) = (false, false) ∧ ({ bv with rechtspersoonArt48 := false }.dienstverrichter, { bv with rechtspersoonArt48 := false }.afnemer) = (false, false) ∧
    ({ natuurlijkPersoon := true, onderdaanLidstaat := false, rechtenUitUniebesluit := true } : Dienstpartij).dienstverrichter = false ∧ ({ natuurlijkPersoon := true, onderdaanLidstaat := false, rechtenUitUniebesluit := true } : Dienstpartij).afnemer = true := by decide

/-! ## Welke informatie (art. 6:230b en 6:230d) -/

/-- De gegevens van art. 6:230b, onder 1 tot en met 13. Een `Bool` zegt of de omstandigheid zich voordoet waarvan het onderdeel afhangt. -/
@[artikel "6:230b"]
inductive Dienstinformatie where
  /-- 1 -/ | naamRechtsvormAdres
  /-- 2 -/ | registerEnNummer (ingeschreven : Bool)
  /-- 3 -/ | bevoegdeInstantieOfLoket (vergunningstelsel : Bool)
  /-- 4 -/ | btwNummer (btwPlichtig : Bool)
  /-- 5 -/ | beroepsordeEnTitel (gereglementeerdBeroep : Bool)
  /-- 6 -/ | algemeneVoorwaarden (hanteertZe : Bool)
  /-- 7 -/ | rechtskeuzeOfForum (hanteertHet : Bool)
  /-- 8 -/ | garantieNaVerkoop (geeftZe : Bool)
  /-- 9 -/ | prijs (vastVooraf : Bool)
  /-- 10 -/ | kenmerken (blijktAlUitContext : Bool)
  /-- 11 -/ | verzekeringOfWaarborg (voorgeschreven : Bool)
  /-- 12, eerste zin -/ | klachtadres
  /-- 12, tweede zin -/ | wettelijkAdres (klachtadresIsGebruikelijk : Bool)
  /-- 13 -/ | geschilbeslechting (gebondenAanCodeOfVereniging : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:230b: moet de dienstverrichter dit uit zichzelf ter beschikking stellen? -/
@[artikel "6:230b"]
def Dienstinformatie.verplicht : Dienstinformatie → Bool
  | .naamRechtsvormAdres | .klachtadres => true
  | .kenmerken b | .wettelijkAdres b => !b
  | .registerEnNummer b | .bevoegdeInstantieOfLoket b | .btwNummer b | .beroepsordeEnTitel b | .algemeneVoorwaarden b | .rechtskeuzeOfForum b | .garantieNaVerkoop b | .prijs b | .verzekeringOfWaarborg b | .geschilbeslechting b => b

/-- Hoe de dienstverrichter met een klacht omgaat (art. 6:230b onder 12, derde zin). Beide zijn een oordeel over het geval. -/
@[artikel "6:230b"]
structure Klachtbehandeling where
  /-- "zo snel mogelijk gereageerd" -/
  snelGereageerd : Bool
  /-- "alles wordt in het werk gesteld om een bevredigende oplossing te vinden": een inspanning, geen resultaat. -/
  allesGedaan : Bool
  opgelost : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:230b onder 12, derde zin: is elke klacht behandeld zoals het moet? Of zij is opgelost, telt niet. -/
@[artikel "6:230b"]
def art6_230b_klachtenBehandeld (klachten : List Klachtbehandeling) : Bool := klachten.all fun k => k.snelGereageerd && k.allesGedaan

/-- Art. 6:230b onder 13, tweede zin: staat de geschillenregeling zoals het moet in dit document? Dat hoeft alleen als de dienstverrichter aan zo'n regeling is gebonden, en in elk document dat zijn diensten in detail beschrijft: dat de regeling er is, en hoe
men aan de details ervan komt. -/
@[artikel "6:230b"]
def art6_230b_regelingInDocument (gebondenAanCodeOfVereniging beschrijftInDetail vermeldtRegeling wijstWegNaarDetails : Bool) : Bool := !(gebondenAanCodeOfVereniging && beschrijftInDetail) || (vermeldtRegeling && wijstWegNaarDetails)

/-- **Wie klachten via een callcenter laat lopen, geeft ook zijn wettelijke adres.** Een klacht hoeft niet te worden opgelost, wel snel beantwoord en serieus genomen. De brochure met alle diensten noemt de geschillencommissie en de weg erheen; een visitekaartje niet. -/
theorem art6_230b_klacht (o m w : Bool) : (Dienstinformatie.wettelijkAdres false).verplicht = true ∧ (Dienstinformatie.wettelijkAdres true).verplicht = false ∧ Dienstinformatie.klachtadres.verplicht = true ∧
    art6_230b_klachtenBehandeld [⟨true, true, o⟩] = true ∧ art6_230b_klachtenBehandeld [⟨true, true, o⟩, ⟨false, true, true⟩] = false ∧ art6_230b_klachtenBehandeld [⟨true, false, true⟩] = false ∧
    art6_230b_regelingInDocument true true m w = (m && w) ∧ art6_230b_regelingInDocument true false m w = true ∧ art6_230b_regelingInDocument false true m w = true := by cases o <;> cases m <;> cases w <;> decide

/-- Aanvullende informatie: op verzoek van de afnemer, en onder 3 ook in elk document dat de diensten in detail beschrijft (art. 6:230d). -/
@[artikel "6:230d"]
inductive AanvullendeDienstinformatie where
  /-- 1: de prijs, de berekening of een kostenraming, als de prijs niet vooraf vaststaat. -/
  | prijsOfRaming (vastVooraf : Bool)
  /-- 2 -/ | beroepsregels (gereglementeerdBeroep : Bool)
  /-- 3: multidisciplinaire activiteiten en hoe belangenconflicten worden voorkomen. -/
  | belangenconflicten
  /-- 4 -/ | gedragscodes (vanToepassing : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:230d: moet de dienstverrichter dit geven? `inDetaildocument`: het gaat om een informatiedocument waarin hij zijn diensten in detail beschrijft; daarin staat onder 3 ook als niemand erom vraagt. -/
@[artikel "6:230d"]
def AanvullendeDienstinformatie.verplicht (i : AanvullendeDienstinformatie) (gevraagd : Bool) (inDetaildocument : Bool := false) : Bool := (gevraagd || (inDetaildocument && i == .belangenconflicten)) && match i with
  | .prijsOfRaming vast => !vast
  | .beroepsregels b | .gedragscodes b => b
  | .belangenconflicten => true

/-- **Heeft de klusser een vast tarief, dan moet dat er staan; heeft hij dat niet, dan moet de klant naar een raming vragen.** Precies een van de twee geldt. -/
theorem art6_230d_prijs (vast : Bool) : (Dienstinformatie.prijs vast).verplicht = !(AanvullendeDienstinformatie.prijsOfRaming vast).verplicht true ∧ (AanvullendeDienstinformatie.prijsOfRaming vast).verplicht false = false := by cases vast <;> decide

/-- **Een advocatenkantoor met belastingadviseurs zet in zijn brochure hoe het belangenconflicten voorkomt, ook als niemand dat vraagt.** Beroepsregels en gedragscodes geeft het alleen op verzoek. Een notaris is geen voorbeeld: zijn dienst valt buiten de
richtlijn, en art. 6:230d geldt alleen voor de dienstverrichters van art. 6:230b, aanhef. -/
theorem art6_230d_brochure (b : Bool) : AanvullendeDienstinformatie.belangenconflicten.verplicht false true = true ∧ AanvullendeDienstinformatie.belangenconflicten.verplicht false = false ∧ AanvullendeDienstinformatie.belangenconflicten.verplicht true = true ∧
    (AanvullendeDienstinformatie.beroepsregels b).verplicht false true = false ∧ (AanvullendeDienstinformatie.gedragscodes b).verplicht false true = false ∧ (AanvullendeDienstinformatie.prijsOfRaming b).verplicht false true = false ∧
    (AanvullendeDienstinformatie.beroepsregels b).verplicht true = b ∧ (AanvullendeDienstinformatie.gedragscodes b).verplicht true = b ∧
    art6_230b_geldt ⟨true, false, true, some .notarisOfDeurwaarder⟩ { natuurlijkPersoon := true } { natuurlijkPersoon := true } = false ∧ art6_230b_geldt ⟨true, false, true, none⟩ { natuurlijkPersoon := true } { natuurlijkPersoon := true } = true := by cases b <;> decide

/-! ## Hoe en wanneer (art. 6:230c, 6:230e en 6:230f) -/

/-- De vier wijzen waaruit de dienstverrichter mag kiezen (art. 6:230c). -/
@[artikel "6:230c"]
inductive Verstrekkingswijze where
  /-- 1 -/ | eigenInitiatief
  /-- 2: gemakkelijk toegankelijk op de plaats van de dienst of van het sluiten. -/
  | opDePlaats (gemakkelijkToegankelijk : Bool)
  /-- 3: gemakkelijk elektronisch toegankelijk op een meegedeeld adres. -/
  | elektronisch (gemakkelijkToegankelijk adresMeegedeeld : Bool)
  /-- 4: in alle documenten waarin de diensten in detail zijn beschreven. -/
  | inDocumenten (inAlle : Bool)
  deriving DecidableEq, Repr

@[artikel "6:230c"]
def Verstrekkingswijze.voldoet : Verstrekkingswijze → Bool
  | .eigenInitiatief => true
  | .opDePlaats g => g
  | .elektronisch g a => g && a
  | .inDocumenten a => a

/-- Art. 6:230e: correct, helder en ondubbelzinnig, en tijdig: voor het sluiten van een schriftelijke overeenkomst, of anders voordat de dienst wordt verricht. -/
@[artikel "6:230e"]
def art6_230e_voldoet (correctEnHelder : Bool) (gegevenOp : Dag) (schriftelijkGeslotenOp : Option Dag) (dienstOp : Dag) : Bool := correctEnHelder && decide (gegevenOp ≤ schriftelijkGeslotenOp.getD dienstOp)

/-- Art. 6:230f: nadere regels kunnen alleen besluiten uitvoeren die op art. 22 lid 6 van de richtlijn zijn gebaseerd. -/
@[artikel "6:230f"]
def art6_230f_nadereRegels (voertBesluitArt22Lid6Uit : Bool) : Bool := voertBesluitArt22Lid6Uit

/-- **Een internetadres op de factuur is te laat**: de informatie moet er zijn voordat de overeenkomst is getekend. Een site die niemand kan vinden, telt niet. -/
theorem art6_230e_factuur (s d : Dag) (h : s < d) : art6_230e_voldoet true d (some s) d = false ∧ art6_230e_voldoet true d none d = true ∧ (Verstrekkingswijze.elektronisch true false).voldoet = false ∧ art6_230f_nadereRegels false = false := by
  simp [art6_230e_voldoet, Verstrekkingswijze.voldoet, art6_230f_nadereRegels, Nat.not_le.2 h]

/-- **De dienstverrichter kiest zelf hoe hij informeert.** Uit zichzelf vertellen is altijd goed; ophangen, op een site zetten of in de brochures drukken alleen als de klant er gemakkelijk bij kan of het in alle brochures staat. -/
theorem art6_230c_keuze (g a : Bool) : Verstrekkingswijze.eigenInitiatief.voldoet = true ∧ (Verstrekkingswijze.opDePlaats g).voldoet = g ∧ (Verstrekkingswijze.elektronisch g a).voldoet = (g && a) ∧ (Verstrekkingswijze.inDocumenten a).voldoet = a := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Toegankelijkheid voor mensen met een handicap (art. 6:230fa–6:230fd) -/

/-- Een onderneming die e-handelsdiensten aan consumenten verleent (art. 6:230fa en 6:230fc lid 1). Bedragen in hele euro's. -/
@[artikel "6:230fa", artikel "6:230fc" 1]
structure Webwinkel where
  werknemers : Nat
  jaaromzet : Nat
  balanstotaal : Nat
  /-- Zij verleent een dienst op afstand, langs elektronische weg en op individueel verzoek van een consument, met het oog op het sluiten van een overeenkomst. -/
  eHandelsdienst : Bool := true
  aanConsumenten : Bool := true
  deriving DecidableEq, Repr

/-- Art. 6:230fc lid 1: een micro-onderneming: minder dan tien werknemers en een omzet of een balanstotaal van ten hoogste twee miljoen euro. -/
@[artikel "6:230fc" 1]
def Webwinkel.micro (w : Webwinkel) : Bool := decide (w.werknemers < 10) && (decide (w.jaaromzet ≤ 2000000) || decide (w.balanstotaal ≤ 2000000))

/-- Waarom een toegankelijkheidseis in dit geval niet geldt (art. 6:230fc lid 2 en 3). -/
@[artikel "6:230fc" 2, artikel "6:230fc" 3]
structure Toegankelijkheidsbezwaar where
  /-- a: naleving zou de dienst wezenlijk veranderen. -/
  fundamenteleWijziging : Bool := false
  /-- b: naleving is een onevenredige last. -/
  onevenredigeLast : Bool := false
  /-- Lid 3: hij kreeg van anderen geld om de toegankelijkheid te verbeteren. -/
  externGefinancierd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:230fc lid 2 en 3: is hij van deze eis vrij? Leeskeuze: elk bezwaar is op zichzelf genoeg. Letterlijk staat er iets anders: de eisen gelden "uitsluitend … voor zover" naleving a geen ingrijpende wijziging
vereist "of" b geen onevenredige last oplevert, zodat zij al gelden als een van beide ontbreekt en alleen wie beide bezwaren heeft, vrij is. Dan zou een onevenredige last alleen nooit helpen, terwijl lid 3 dat beroep apart regelt. -/
@[artikel "6:230fc" 2, artikel "6:230fc" 3]
def Toegankelijkheidsbezwaar.slaagt (b : Toegankelijkheidsbezwaar) : Bool := b.fundamenteleWijziging || (b.onevenredigeLast && !b.externGefinancierd)

/-- De plichten van art. 6:230fb. -/
@[artikel "6:230fb" 1, artikel "6:230fb" 2]
structure Toegankelijkheidsnaleving where
  /-- Lid 1: de dienst voldoet aan de voorschriften van de bijlagen, of wordt vermoed dat te doen. -/
  dienstVoldoet : Bool
  /-- Lid 2 onder a en b: de informatie is opgesteld en ook voor mensen met een handicap beschikbaar, schriftelijk en mondeling. -/
  informatieOpgesteld : Bool := true
  informatieToegankelijk : Bool := true
  /-- c: bewaard zolang de dienst in werking is. -/
  bewaard : Bool := true
  /-- d en e: procedures, ook bij veranderingen. -/
  procedures : Bool := true
  /-- f: bij een gebrek is onmiddellijk ingegrepen. `none`: er was geen gebrek. -/
  onmiddellijkHersteld : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 6:230fb en 6:230fc: voldoet de onderneming? Een micro-onderneming heeft deze plichten niet. Een bezwaar van lid 2 raakt alleen de voorschriften, niet de andere plichten. -/
@[artikel "6:230fb" 1, artikel "6:230fb" 2, artikel "6:230fc" 1, artikel "6:230fc" 2]
def Webwinkel.toegankelijkGenoeg (w : Webwinkel) (n : Toegankelijkheidsnaleving) (b : Toegankelijkheidsbezwaar) : Bool :=
  !(w.eHandelsdienst && w.aanConsumenten) || w.micro ||
    ((n.dienstVoldoet || b.slaagt) && n.informatieOpgesteld && n.informatieToegankelijk && n.bewaard && n.procedures && n.onmiddellijkHersteld.getD true)

/-- Waaraan de dienst voldoet (art. 6:230fd). -/
@[artikel "6:230fd" 1, artikel "6:230fd" 2]
inductive Normbasis where
  /-- Lid 2 onder a: een geharmoniseerde norm. -/
  | geharmoniseerdeNorm (bekendgemaaktInPublicatieblad vanKracht : Bool)
  /-- Lid 2 onder b: een technische specificatie. `bestrijktVoorschriften`: voor zover zij de voorschriften bestrijkt. -/
  | technischeSpecificatie (bestrijktVoorschriften : Bool)
  | geen
  deriving DecidableEq, Repr

/-- Art. 6:230fd lid 1 en 2: wordt vermoed dat de dienst aan de eisen van bijlage I voldoet? -/
@[artikel "6:230fd" 1, artikel "6:230fd" 2]
def Normbasis.vermoeden : Normbasis → Bool
  | .geharmoniseerdeNorm b k => b && k
  | .technischeSpecificatie b => b
  | .geen => false

/-- Art. 6:230fd lid 3 en 4: wordt vermoed dat hij ook aan toegankelijkheidseisen uit andere Uniehandelingen voldoet? Via afdeling VI van bijlage I, rechtstreeks of via een norm die aan de richtlijn voldoet, tenzij die andere handeling iets anders zegt. -/
@[artikel "6:230fd" 3, artikel "6:230fd" 4]
def art6_230fd_andereHandelingen (voldoetAanAfdelingVI : Bool) (norm : Normbasis) (normVoldoetAanRichtlijn andereHandelingZegtAnders : Bool) : Bool := (voldoetAanAfdelingVI || (norm.vermoeden && normVoldoetAanRichtlijn)) && !andereHandelingZegtAnders

/-- **Een kleine webwinkel hoeft niet toegankelijk te zijn voor slechtzienden, een grote wel.** Met tien mensen in dienst vervalt de vrijstelling, hoe laag de omzet ook is. -/
theorem art6_230fc_klein (n : Toegankelijkheidsnaleving) (b : Toegankelijkheidsbezwaar) (o t : Nat) (h : o ≤ 2000000) : (Webwinkel.mk 9 o t true true).toegankelijkGenoeg n b = true ∧ (Webwinkel.mk 10 o t true true).micro = false ∧
    (Webwinkel.mk 10 o t true true).toegankelijkGenoeg { n with dienstVoldoet := false } {} = false := by
  refine ⟨by simp [Webwinkel.toegankelijkGenoeg, Webwinkel.micro, h], by simp [Webwinkel.micro], by simp [Webwinkel.toegankelijkGenoeg, Webwinkel.micro, Toegankelijkheidsbezwaar.slaagt]⟩

/-- **Een onevenredige last is op zichzelf genoeg, maar wie subsidie kreeg om zijn site aan te passen, kan niet zeggen dat dat te duur is.** Wel dat zijn dienst dan iets heel anders wordt. -/
theorem art6_230fc_subsidie (l : Bool) : (Toegankelijkheidsbezwaar.mk false l true).slaagt = false ∧ (Toegankelijkheidsbezwaar.mk true l true).slaagt = true ∧ (Toegankelijkheidsbezwaar.mk false true false).slaagt = true := by cases l <;> decide

/-- **Een norm die nog niet is bekendgemaakt, geeft geen vermoeden.** Het vermoeden vervangt het bewijs dat de dienst aan lid 1 van art. 6:230fb voldoet. -/
theorem art6_230fd_norm (w : Webwinkel) (k : Bool) : (Normbasis.geharmoniseerdeNorm false k).vermoeden = false ∧ w.toegankelijkGenoeg { dienstVoldoet := (Normbasis.geharmoniseerdeNorm true true).vermoeden } {} = true ∧
    art6_230fd_andereHandelingen false (.geharmoniseerdeNorm true true) true false = true ∧ art6_230fd_andereHandelingen true .geen false true = false := by
  refine ⟨by cases k <;> decide, ?_, by decide, by decide⟩
  simp [Webwinkel.toegankelijkGenoeg, Normbasis.vermoeden]

/-! ## Grenzen -/

/-- **Precies twee miljoen is nog klein, een euro meer niet**, en een laag balanstotaal is ook genoeg (art. 6:230fc lid 1). -/
theorem art6_230fc_precies : (Webwinkel.mk 9 2000000 9000000 true true).micro = true ∧ (Webwinkel.mk 9 2000001 2000001 true true).micro = false ∧ (Webwinkel.mk 9 9000000 2000000 true true).micro = true := by decide

/-- **De plicht geldt alleen voor e-handel met consumenten.** Verkoopt een groot bedrijf alleen aan bedrijven, of niet elektronisch, dan niet. -/
theorem art6_230fb_alleenConsument (b e c : Bool) (h : b = false) (hx : (e && c) = false) : (Webwinkel.mk 500 90000000 90000000 e c).toegankelijkGenoeg { dienstVoldoet := b } {} = true ∧ (Webwinkel.mk 500 90000000 90000000 true true).toegankelijkGenoeg { dienstVoldoet := b } {} = false := by
  subst h; cases e <;> cases c <;> first | decide | cases hx

/-- **Een norm die niet aan de richtlijn voldoet, helpt ook voor andere Europese regels niet**, en kenmerken die al blijken, hoeft de dienstverrichter niet te vertellen. -/
theorem art6_230fd_normEnRichtlijn : art6_230fd_andereHandelingen false (.geharmoniseerdeNorm true true) false false = false ∧ art6_230fd_andereHandelingen false .geen true false = false ∧ (Dienstinformatie.kenmerken true).verplicht = false ∧ (Dienstinformatie.kenmerken false).verplicht = true := by decide

end Wetgeving.BurgerlijkWetboek
