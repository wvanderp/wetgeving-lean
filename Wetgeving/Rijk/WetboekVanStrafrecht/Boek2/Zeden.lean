import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Strafbepaling
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.GeweldZedenMensenhandel

/-!
# Wetboek van Strafrecht, Boek 2, titel XIV: seksuele misdrijven (art. 239–254d)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

De Wet seksuele misdrijven verving de titel op 1 juli 2024. Niet de dwang maar het ontbreken van de wil staat nu voorop, en onder de zestien
telt alleen de leeftijd. De regels die daarvoor golden, staan in `Zeden2024.lean`. Leeftijden zijn in jaren.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Art. 239 en 244: begrippen -/

/-- Wie de seksuele handelingen uitvoert (art. 239 lid 1 en 2). -/
@[artikel "239" 1, artikel "239" 2]
inductive Verrichting where
  /-- De dader verricht ze met de ander. -/
  | zelf
  /-- De dader laat de ander ze verrichten met hem, met zichzelf of met een derde. -/
  | laatVerrichtenMetDader | laatVerrichtenMetZichzelf | laatVerrichtenMetDerde
  /-- De dader laat een derde ze met de ander verrichten. -/
  | laatOndergaanDoorDerde
  /-- Er zijn geen seksuele handelingen, of de verdachte liet ze niet verrichten. -/
  | geen
  deriving DecidableEq, Repr

/-- Art. 239 lid 1 en 2: verricht hij in de zin van deze titel seksuele handelingen met een persoon of kind? -/
@[artikel "239" 1, artikel "239" 2]
def Verrichting.geldt (v : Verrichting) : Bool := v != .geen

/-- Art. 244: de wil ontbreekt in ieder geval bij wie bewusteloos, verminderd bij bewustzijn of lichamelijk onmachtig is, of door een stoornis,
aandoening of handicap zijn wil niet of onvolkomen kan bepalen, uiten of weerstand kan bieden. -/
@[artikel "244"]
def art244_wilOntbreekt (bewusteloosOfOnmachtig stoornisVerhindertWil : Bool) : Bool := bewusteloosOfOnmachtig || stoornisVerhindertWil

/-! ## Art. 240–243 en 245–250: aanranding en verkrachting -/

/-- Art. 240: schuldaanranding. -/
@[artikel "240"]
def art240 : Strafbepaling := strafbaar sr!"240" 0 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 241 lid 1: opzetaanranding. -/
@[artikel "241" 1]
def art241_lid1 : Strafbepaling := strafbaar sr!"241" 1 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 241 lid 2: gekwalificeerde opzetaanranding: met dwang, geweld of bedreiging. -/
@[artikel "241" 2]
def art241_lid2 : Strafbepaling := strafbaar sr!"241" 2 (gevangenisOfBoete (jaar 8) .vijfde)
/-- Art. 242: schuldverkrachting. -/
@[artikel "242"]
def art242 : Strafbepaling := strafbaar sr!"242" 0 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 243 lid 1: opzetverkrachting. -/
@[artikel "243" 1]
def art243_lid1 : Strafbepaling := strafbaar sr!"243" 1 (gevangenisOfBoete (jaar 9) .vijfde)
/-- Art. 243 lid 2: gekwalificeerde opzetverkrachting. -/
@[artikel "243" 2]
def art243_lid2 : Strafbepaling := strafbaar sr!"243" 2 (gevangenisOfBoete (jaar 12) .vijfde)
/-- Art. 245 lid 1: aanranding van iemand van zestien of zeventien. -/
@[artikel "245" 1]
def art245_lid1 : Strafbepaling := strafbaar sr!"245" 1 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 245 lid 2: met dwang, geweld of bedreiging. -/
@[artikel "245" 2]
def art245_lid2 : Strafbepaling := strafbaar sr!"245" 2 (gevangenisOfBoete (jaar 8) .vijfde)
/-- Art. 246 lid 1: verkrachting van iemand van zestien of zeventien. -/
@[artikel "246" 1]
def art246_lid1 : Strafbepaling := strafbaar sr!"246" 1 (gevangenisOfBoete (jaar 9) .vijfde)
/-- Art. 246 lid 2: met dwang, geweld of bedreiging. -/
@[artikel "246" 2]
def art246_lid2 : Strafbepaling := strafbaar sr!"246" 2 (gevangenisOfBoete (jaar 12) .vijfde)
/-- Art. 247 lid 1: aanranding van een kind van twaalf tot zestien. -/
@[artikel "247" 1]
def art247_lid1 : Strafbepaling := strafbaar sr!"247" 1 (gevangenisOfBoete (jaar 8) .vijfde)
/-- Art. 247 lid 2: met dwang, geweld of bedreiging. -/
@[artikel "247" 2]
def art247_lid2 : Strafbepaling := strafbaar sr!"247" 2 (gevangenisOfBoete (jaar 10 + maand 8) .vijfde)
/-- Art. 248 lid 1: verkrachting van een kind van twaalf tot zestien. -/
@[artikel "248" 1]
def art248_lid1 : Strafbepaling := strafbaar sr!"248" 1 (gevangenisOfBoete (jaar 12) .vijfde)
/-- Art. 248 lid 2: met dwang, geweld of bedreiging. -/
@[artikel "248" 2]
def art248_lid2 : Strafbepaling := strafbaar sr!"248" 2 (gevangenisOfBoete (jaar 15) .vijfde)
/-- Art. 249 lid 1: aanranding van een kind onder de twaalf. -/
@[artikel "249" 1]
def art249_lid1 : Strafbepaling := strafbaar sr!"249" 1 (gevangenisOfBoete (jaar 10) .vijfde)
/-- Art. 249 lid 2: met dwang, geweld of bedreiging. -/
@[artikel "249" 2]
def art249_lid2 : Strafbepaling := strafbaar sr!"249" 2 (gevangenisOfBoete (jaar 13 + maand 4) .vijfde)
/-- Art. 250 lid 1: verkrachting van een kind onder de twaalf. -/
@[artikel "250" 1]
def art250_lid1 : Strafbepaling := strafbaar sr!"250" 1 (gevangenisOfBoete (jaar 15) .vijfde)
/-- Art. 250 lid 2: met dwang, geweld of bedreiging. -/
@[artikel "250" 2]
def art250_lid2 : Strafbepaling := strafbaar sr!"250" 2 (gevangenisOfBoete (jaar 18) .vijfde)

/-- Art. 245 lid 1 en 246 lid 1: de omstandigheden waaronder seks met iemand van zestien of zeventien strafbaar is. -/
@[artikel "245" 1, artikel "246" 1]
structure Jeugdomstandigheden where
  /-- a: eigen kind, kind in zijn gezin of onder zijn gezag, aan zijn zorg, waakzaamheid of opleiding toevertrouwd, of ondergeschikt. -/
  afhankelijk : Bool := false
  /-- b: een bijzonder kwetsbare positie, zoals door een stoornis, handicap, afhankelijkheid of onmacht. -/
  kwetsbaar : Bool := false
  /-- c: misbruik van feitelijk overwicht, giften of beloften van geld of goed, of misleiding. -/
  overwichtGiftenOfMisleiding : Bool := false
  /-- d: het kind stelt zich tegen betaling beschikbaar voor seksuele handelingen met een derde. -/
  tegenBetaling : Bool := false
  deriving DecidableEq, Repr

/-- Is er een van de omstandigheden a tot en met d? -/
@[artikel "245" 1, artikel "246" 1]
def Jeugdomstandigheden.eenVan (o : Jeugdomstandigheden) : Bool :=
  o.afhankelijk || o.kwetsbaar || o.overwichtGiftenOfMisleiding || o.tegenBetaling

/-- De feiten van art. 240 tot en met 250. -/
@[artikel "240", artikel "241", artikel "242", artikel "243", artikel "245", artikel "246", artikel "247", artikel "248", artikel "249",
  artikel "250"]
structure SeksueelFeit where
  verrichting : Verrichting := .zelf
  /-- De handelingen bestaan mede uit het seksueel binnendringen van het lichaam. -/
  binnendringen : Bool := false
  leeftijd : Nat
  /-- De ander wilde niet, buiten de gevallen van art. 244. -/
  wilOntbreekt : Bool := false
  /-- Een van de toestanden van art. 244. -/
  bewusteloosOfOnmachtig : Bool := false
  stoornisVerhindertWil : Bool := false
  /-- De dader weet dat de wil ontbreekt (art. 241 en 243). -/
  weet : Bool := false
  /-- De dader heeft ernstige reden om dat te vermoeden (art. 240 en 242). -/
  ernstigeReden : Bool := false
  /-- Voorafgegaan door, vergezeld van of gevolgd door dwang, geweld of bedreiging. -/
  dwang : Bool := false
  jeugd : Jeugdomstandigheden := {}
  /-- Art. 247 lid 3 en 248 lid 3: leeftijdsgenoten in een gelijkwaardige situatie. -/
  gelijkwaardigeLeeftijdsgenoten : Bool := false
  deriving DecidableEq, Repr

/-- Ontbreekt de wil? -/
@[artikel "240", artikel "244"]
def SeksueelFeit.zonderWil (f : SeksueelFeit) : Bool :=
  f.wilOntbreekt || art244_wilOntbreekt f.bewusteloosOfOnmachtig f.stoornisVerhindertWil

/-- Art. 247 lid 3 en 248 lid 3: niet strafbaar. Interpretatiekeuze: bij dwang, geweld of bedreiging is de situatie nooit gelijkwaardig. -/
@[artikel "247" 3, artikel "248" 3]
def SeksueelFeit.vrijgesteld (f : SeksueelFeit) : Bool := f.gelijkwaardigeLeeftijdsgenoten && !f.dwang

/-- Art. 240–250: elke bepaling met de vraag of zij is vervuld, van zwaar naar licht. Interpretatiekeuze bij art. 240 en 242: de wil moet echt
ontbreken; de andere lezing vindt een ernstig vermoeden genoeg. -/
@[artikel "240", artikel "241" 1, artikel "241" 2, artikel "242", artikel "243" 1, artikel "243" 2, artikel "245" 1, artikel "245" 2,
  artikel "246" 1, artikel "246" 2, artikel "247" 1, artikel "247" 2, artikel "248" 1, artikel "248" 2, artikel "249" 1, artikel "249" 2,
  artikel "250" 1, artikel "250" 2]
def SeksueelFeit.ladder (f : SeksueelFeit) : List (Bool × Strafbepaling) :=
  let s := f.verrichting.geldt
  let p := s && f.binnendringen
  let onder12 := decide (f.leeftijd < 12)
  let van12tot16 := decide (12 ≤ f.leeftijd) && decide (f.leeftijd < 16) && !f.vrijgesteld
  let van16tot18 := decide (16 ≤ f.leeftijd) && decide (f.leeftijd < 18) && f.jeugd.eenVan
  let opzet := f.zonderWil && f.weet
  let schuld := f.zonderWil && f.ernstigeReden
  [(p && onder12 && f.dwang, art250_lid2), (p && onder12, art250_lid1), (p && van12tot16 && f.dwang, art248_lid2),
   (s && onder12 && f.dwang, art249_lid2), (p && van12tot16, art248_lid1), (p && opzet && f.dwang, art243_lid2),
   (p && van16tot18 && f.dwang, art246_lid2), (s && van12tot16 && f.dwang, art247_lid2), (s && onder12, art249_lid1),
   (p && opzet, art243_lid1), (p && van16tot18, art246_lid1), (s && van12tot16, art247_lid1), (s && opzet && f.dwang, art241_lid2),
   (s && van16tot18 && f.dwang, art245_lid2), (s && opzet, art241_lid1), (s && van16tot18, art245_lid1), (p && schuld, art242),
   (s && schuld, art240)]

/-- Art. 240–250 met art. 55 lid 1: van alle vervulde bepalingen geldt de zwaarste. -/
@[artikel "55" 1]
def SeksueelFeit.toepasselijk (f : SeksueelFeit) : Option Strafbepaling := hoogsteTrede f.ladder

/-- De ladder loopt voor elk feit van zwaar naar licht, zodat de eerste vervulde trede de zwaarste is. -/
theorem SeksueelFeit.ladder_aflopend (f : SeksueelFeit) :
    (f.ladder.map (·.2.gevangenis)).Pairwise (· ≥ ·) := by
  show ([art250_lid2, art250_lid1, art248_lid2, art249_lid2, art248_lid1, art243_lid2, art246_lid2, art247_lid2, art249_lid1, art243_lid1,
    art246_lid1, art247_lid1, art241_lid2, art245_lid2, art241_lid1, art245_lid1, art242, art240].map (·.gevangenis)).Pairwise (· ≥ ·)
  decide

/-- **Onder de twaalf is elke seksuele handeling strafbaar met ten minste tien jaar**, wat het kind ook wilde, wat de dader ook dacht en hoe oud
hij ook is. De uitzondering voor leeftijdsgenoten begint pas bij twaalf. -/
theorem zeden_onder12 (f : SeksueelFeit) (hs : f.verrichting.geldt = true) (hl : f.leeftijd < 12) :
    ∃ b, f.toepasselijk = some b ∧ jaar 10 ≤ b.gevangenis := by
  have h12 : ¬ 12 ≤ f.leeftijd := by omega
  cases hp : f.binnendringen <;> cases hd : f.dwang <;>
    simp only [SeksueelFeit.toepasselijk, SeksueelFeit.ladder, hoogsteTrede, hs, hl, h12, hp, hd, decide_true, decide_false, Bool.and_true,
      Bool.and_false, Bool.true_and, Bool.false_and, List.find?_cons, Option.map_some] <;>
    exact ⟨_, rfl, by decide⟩

/-- **Van twaalf tot zestien is seks strafbaar, tenzij het leeftijdsgenoten in een gelijkwaardige situatie zijn.** Instemming alleen helpt niet. -/
theorem zeden_onder16 (f : SeksueelFeit) (hs : f.verrichting.geldt = true) (hl : f.leeftijd < 16) (hv : f.vrijgesteld = false) :
    f.toepasselijk.isSome = true := by
  by_cases h12 : f.leeftijd < 12
  · obtain ⟨b, hb, _⟩ := zeden_onder12 f hs h12; simp [hb]
  · have h : 12 ≤ f.leeftijd := by omega
    simp [SeksueelFeit.toepasselijk, SeksueelFeit.ladder, hoogsteTrede, hs, hl, h, hv, Option.isSome_map, List.find?_isSome]

/-- **Vanaf zestien is gewenste seks vrij, tenzij een van de vier omstandigheden speelt.** Voor meerderjarigen tellen die omstandigheden niet
eens: dan beslist alleen de wil. -/
theorem zeden_vanaf16 (f : SeksueelFeit) (hl : 16 ≤ f.leeftijd) (hw : f.zonderWil = false) (ho : f.jeugd.eenVan = false ∨ 18 ≤ f.leeftijd) :
    f.toepasselijk = none := by
  have h1 : ¬ f.leeftijd < 12 := by omega
  have h2 : ¬ f.leeftijd < 16 := by omega
  rcases ho with ho | ho
  · simp [SeksueelFeit.toepasselijk, SeksueelFeit.ladder, hoogsteTrede, h1, h2, hw, ho]
  · have h3 : ¬ f.leeftijd < 18 := by omega
    simp [SeksueelFeit.toepasselijk, SeksueelFeit.ladder, hoogsteTrede, h1, h2, h3, hw]

/-- **Wie een ander laat misbruiken, wordt bestraft als wie het zelf doet.** Art. 239 vervangt de aparte bepalingen over koppelarij en het
teweegbrengen van ontucht met een derde. -/
theorem art239_pooier (f : SeksueelFeit) (v : Verrichting) (h : v ≠ .geen) :
    ({ f with verrichting := v } : SeksueelFeit).toepasselijk = ({ f with verrichting := .zelf } : SeksueelFeit).toepasselijk := by
  have : v.geldt = Verrichting.zelf.geldt := by cases v <;> first | rfl | exact absurd rfl h
  simp only [SeksueelFeit.toepasselijk, SeksueelFeit.ladder, SeksueelFeit.zonderWil, SeksueelFeit.vrijgesteld, this]

/-- **Verkrachting vraagt geen dwang meer.** Wie weet dat de ander niet wil en doorgaat, kan negen jaar krijgen. Wie het had moeten begrijpen
vier. Met dwang wordt het twaalf. -/
theorem verkrachting_zonderDwang :
    let f : SeksueelFeit := { binnendringen := true, leeftijd := 30, wilOntbreekt := true, ernstigeReden := true }
    f.toepasselijk = some art242 ∧ ({ f with weet := true } : SeksueelFeit).toepasselijk = some art243_lid1 ∧
    ({ f with weet := true, dwang := true } : SeksueelFeit).toepasselijk = some art243_lid2 ∧
    ({ f with wilOntbreekt := false, stoornisVerhindertWil := true } : SeksueelFeit).toepasselijk = some art242 := by decide

/-! ## Art. 250a en 251: voorbereiden en benaderen -/

/-- Art. 250a: zich of een ander middelen, inlichtingen, kennis of vaardigheden verschaffen voor seksueel misbruik van een kind. -/
@[artikel "250a"]
def art250a : Strafbepaling := strafbaar sr!"250a" 0 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 250a: het beoogde misdrijf is art. 247, 248, 249 of 250. -/
@[artikel "250a"]
def art250a_vervuld (opzettelijkVerschaffenOfTrachten kennisVerwervenOfBijbrengen : Bool) (misdrijf : Artikelnr) : Bool :=
  (opzettelijkVerschaffenOfTrachten || kennisVerwervenOfBijbrengen) && srs!"247 t/m 250".bevat misdrijf

/-- **Een handleiding voor misbruik van een zestienjarige valt buiten art. 250a.** Voor verkrachting (art. 246) blijft de algemene voorbereiding
van art. 46 over, voor aanranding (art. 245 lid 1, zes jaar) niets. -/
theorem art250a_zestien (v k : Bool) : art250a_vervuld v k sr!"245" = false ∧ art250a_vervuld v k sr!"246" = false ∧
    art246_lid1.voorbereidingStrafbaar = true ∧ art245_lid1.voorbereidingStrafbaar = false := by cases v <;> cases k <;> decide

/-- Art. 251 lid 1: iemand onder de zestien seksueel benaderen. -/
@[artikel "251" 1]
def art251_lid1 : Strafbepaling := strafbaar sr!"251" 1 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 251 lid 2: iemand van zestien of zeventien, onder de omstandigheden van art. 245 lid 1. -/
@[artikel "251" 2]
def art251_lid2 : Strafbepaling := strafbaar sr!"251" 2 (gevangenisOfBoete (jaar 1 + maand 6) .vierde)

/-- Met wie de dader te maken heeft: iemand van een bepaalde leeftijd, of iemand die zich zo voordoet, zoals een agent. -/
@[artikel "251" 1, artikel "251" 2]
structure Doelpersoon where
  leeftijd : Nat
  /-- De leeftijd waarvoor iemand zich voordoet. -/
  voorgewendeLeeftijd : Option Nat := none
  deriving DecidableEq, Repr

/-- Van minstens `van` en jonger dan `tot`, echt of voorgewend. -/
@[artikel "251" 1, artikel "251" 2]
def Doelpersoon.tussen (d : Doelpersoon) (van tot : Nat) : Bool :=
  (decide (van ≤ d.leeftijd) && decide (d.leeftijd < tot)) || d.voorgewendeLeeftijd.any fun l => decide (van ≤ l) && decide (l < tot)

/-- Art. 251 lid 1: de gedragingen. -/
@[artikel "251" 1]
inductive Benadering where
  /-- a: indringend mondeling of schriftelijk seksueel benaderen; `schadelijk` te achten voor kinderen onder de zestien. -/
  | woorden (indringend schadelijk : Bool)
  /-- b: getuige laten zijn van een seksuele handeling of weergave. -/
  | getuige (schadelijk : Bool)
  /-- c: een ontmoeting voor seksuele doeleinden voorstellen en iets doen om haar te verwezenlijken. -/
  | ontmoeting (handelingTotVerwezenlijking : Bool)
  deriving DecidableEq, Repr

/-- Art. 251 lid 1: is het een van de gedragingen? -/
@[artikel "251" 1]
def Benadering.telt : Benadering → Bool
  | .woorden i s => i && s
  | .getuige s => s
  | .ontmoeting h => h

/-- Art. 251: welk lid geldt? Lid 3 stelt een leeftijdsgenoot in een gelijkwaardige situatie vrij, maar alleen voor de ontmoeting (onder c) en
alleen als het kind minstens twaalf is. -/
@[artikel "251" 1, artikel "251" 2, artikel "251" 3]
def art251_toepasselijk (b : Benadering) (d : Doelpersoon) (o : Jeugdomstandigheden) (gelijkwaardigeLeeftijdsgenoten : Bool) :
    Option Strafbepaling :=
  if !b.telt then none
  else if d.tussen 0 16 then
    art251_lid1.als !(gelijkwaardigeLeeftijdsgenoten && b == .ontmoeting true && d.tussen 12 16 && !d.tussen 0 12)
  else art251_lid2.als (d.tussen 16 18 && o.eenVan)

/-- **De lokpuber werkt bij benaderen, niet bij het misbruik zelf.** Voor art. 251 telt de leeftijd waarvoor iemand zich uitgeeft; art. 247 tot
en met 250 vragen een echt kind. -/
theorem art251_lokpuber (o : Jeugdomstandigheden) (l : Nat) (h : l < 16) :
    art251_toepasselijk (.ontmoeting true) { leeftijd := 40, voorgewendeLeeftijd := some l } o false = some art251_lid1 ∧
    ({ binnendringen := true, leeftijd := 40 } : SeksueelFeit).toepasselijk = none := by
  refine ⟨?_, by decide⟩
  simp [art251_toepasselijk, Benadering.telt, Doelpersoon.tussen, h, Strafbepaling.als]

/-- **Twee vijftienjarigen mogen seks hebben en ervoor afspreken, maar een te expliciet bericht kan strafbaar zijn.** De uitzondering van lid 3
geldt niet voor woorden en beelden. Of een bericht tussen hen "schadelijk te achten" is, moet dan de uitkomst redden. -/
theorem art251_leeftijdsgenoten :
    ({ binnendringen := true, leeftijd := 15, gelijkwaardigeLeeftijdsgenoten := true } : SeksueelFeit).toepasselijk = none ∧
    art251_toepasselijk (.ontmoeting true) { leeftijd := 15 } {} true = none ∧
    art251_toepasselijk (.woorden true true) { leeftijd := 15 } {} true = some art251_lid1 := by decide

/-! ## Art. 252–253a: beelden, voorstellingen en voorwerpen -/

/-- Art. 252: beeldmateriaal van seksueel misbruik van kinderen. -/
@[artikel "252"]
def art252 : Strafbepaling := strafbaar sr!"252" 0 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 252: de handelingen zijn verspreiden, aanbieden, openlijk tentoonstellen, vervaardigen, in-, door- of uitvoeren, verwerven, bezitten en
zich toegang verschaffen. "Kennelijk" onder de achttien en "schijnbaar" betrokken zijn genoeg. -/
@[artikel "252"]
def art252_vervuld (w : Weergave) (seksueel kennelijkOnder18 echtOfSchijnbaarBetrokken handeling : Bool) : Bool :=
  w.visueel && seksueel && kennelijkOnder18 && echtOfSchijnbaarBetrokken && handeling

/-- **Een versleutelde schijf met misbruikbeelden telt als beeld, een geschreven verhaal niet.** -/
theorem art252_tekst (o k b h : Bool) : art252_vervuld .geenBeeld o k b h = false ∧
    art252_vervuld (.gegevens true true) true true true true = true := by simp [art252_vervuld, Weergave.visueel]

/-- Art. 253: opzettelijk een voorstelling bijwonen met seksuele handelingen van iemand onder de achttien, of met zulke beelden. -/
@[artikel "253"]
def art253 : Strafbepaling := strafbaar sr!"253" 0 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 253: de bestanddelen. -/
@[artikel "253"]
def art253_vervuld (opzettelijkBijgewoond seksueel onder18EchtOfSchijnbaar beeldVanArt252Getoond : Bool) : Bool :=
  opzettelijkBijgewoond && ((seksueel && onder18EchtOfSchijnbaar) || beeldVanArt252Getoond)

/-- Kijken in een zaal is even zwaar bedreigd als het beeld zelf bezitten; voor geen van beide kan een taakstraf volstaan (art. 22b). -/
theorem art253_alsBezit (bijgewoond : Bool) : art253_vervuld bijgewoond false false true = bijgewoond ∧ art253.straf = art252.straf ∧
    [art252, art253].all (fun b => !art22b_taakstrafToegestaan { artikel := b.plaats.artikel, straf := b.straf }) = true := by
  cases bijgewoond <;> decide

/-- Art. 253a: een kindersekspop. -/
@[artikel "253a"]
def art253a : Strafbepaling := strafbaar sr!"253a" 0 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 253a: een voorwerp met het uiterlijk van een kind, of een lichaamsdeel daarvan, onder de zestien, bestemd voor seksuele handelingen. -/
@[artikel "253a"]
def art253a_vervuld (uiterlijkOnder16 bestemdVoorSeksueleHandelingen handeling : Bool) : Bool :=
  uiterlijkOnder16 && bestemdVoorSeksueleHandelingen && handeling

/-! ## Art. 254 en 254a: strafverzwaring en bijkomende straffen -/

/-- De omstandigheden van art. 254. -/
@[artikel "254" 1, artikel "254" 2, artikel "254" 3]
structure Zedenverzwaring where
  /-- Lid 1 onder a. -/
  personen : Nat := 1
  /-- Onder b: een ambtenaar tegen iemand onder zijn gezag of waakzaamheid; personeel van een penitentiaire inrichting, tbs-kliniek of zorginstelling
  tegen een toevertrouwde bewoner of patiënt; of een zorgverlener tegen wie zich tot hem wendde. -/
  ambtInrichtingOfZorg : Bool := false
  /-- Onder c. -/
  beroepOfGewoonte : Bool := false
  /-- Onder d (a en b van art. 245 lid 1) en e (tegen betaling). -/
  jeugd : Jeugdomstandigheden := {}
  /-- Lid 2: zwaar lichamelijk letsel, of levensgevaar te duchten. -/
  zwaarLetselOfLevensgevaar : Bool := false
  /-- Lid 3. -/
  dood : Bool := false
  deriving DecidableEq, Repr

/-- Art. 254 lid 3: een seksueel misdrijf met de dood als gevolg. -/
@[artikel "254" 3]
def art254_lid3 : Strafbepaling := strafbaar sr!"254" 3 levenslangOfBoete

/-- Art. 254 lid 2 en 3: de misdrijven waarbij letsel en dood tellen. -/
@[artikel "254" 2, artikel "254" 3]
def art254_metGevolg : Opsomming := srs!"241, 243, 245 t/m 250"

/-- Art. 254 lid 1 en 2: is er een grond voor drie jaar extra? -/
@[artikel "254" 1, artikel "254" 2]
def Zedenverzwaring.drieJaar (v : Zedenverzwaring) (a : Artikelnr) : Bool :=
  (decide (2 ≤ v.personen) && srs!"240 t/m 253".bevat a) ||
  (v.ambtInrichtingOfZorg && srs!"240 t/m 243".bevat a) ||
  (v.beroepOfGewoonte && srs!"245 t/m 253a".bevat a) ||
  ((v.jeugd.afhankelijk || v.jeugd.kwetsbaar) && srs!"247 t/m 250, 251 t/m 253".bevat a) ||
  (v.jeugd.tegenBetaling && srs!"247 t/m 250".bevat a) ||
  (v.zwaarLetselOfLevensgevaar && art254_metGevolg.bevat a)

/-- Art. 254: de straf na verzwaring. Interpretatiekeuze: meer gronden tegelijk geven één keer drie jaar; de andere lezing telt lid 1 en lid 2 bij
elkaar op. -/
@[artikel "254" 1, artikel "254" 2, artikel "254" 3]
def Zedenverzwaring.toepassen (v : Zedenverzwaring) (b : Strafbepaling) : Strafbepaling :=
  if v.dood && art254_metGevolg.bevat b.plaats.artikel then art254_lid3
  else if v.drieJaar b.plaats.artikel then b.wijzig (·.jarenHoger 3) else b

/-- **Een vast aantal jaren weegt het zwaarst bij de lichtste feiten.** In vereniging wordt schuldaanranding van twee naar vijf jaar gebracht;
verkrachting van een jong kind met geweld van achttien naar eenentwintig. Tot 1 juli 2024 kwam er overal een derde bij. -/
theorem art254_vastAantal :
    let v : Zedenverzwaring := { personen := 2 }
    (v.toepassen art240).gevangenis = jaar 5 ∧ (v.toepassen art250_lid2).gevangenis = jaar 21 := by decide

/-- **Bij schuldverkrachting met dodelijke afloop stijgt de straf niet.** Lid 2 en 3 noemen art. 240 en 242 niet. Bij opzet, en bij elk
kind, staat er dan levenslang op. Er blijft vervolging wegens dood door schuld (art. 307) over. -/
theorem art254_schuldMetDood :
    let v : Zedenverzwaring := { dood := true, zwaarLetselOfLevensgevaar := true }
    v.toepassen art242 = art242 ∧ v.toepassen art240 = art240 ∧
    [art241_lid1, art243_lid1, art245_lid1, art246_lid1, art247_lid1, art248_lid1, art249_lid1, art250_lid1].all
      (fun b => v.toepassen b == art254_lid3) = true := by decide

/-- **De arts die een volwassen patiënt misbruikt krijgt drie jaar extra, wie een veertienjarige patiënt misbruikt langs een andere weg ook.** Onder b
geldt alleen voor art. 240 tot en met 243; bij kinderen onder de zestien is het de toevertrouwde zorg (onder d). -/
theorem art254_arts :
    ({ ambtInrichtingOfZorg := true } : Zedenverzwaring).drieJaar sr!"241" = true ∧
    ({ ambtInrichtingOfZorg := true } : Zedenverzwaring).drieJaar sr!"247" = false ∧
    ({ jeugd := { afhankelijk := true } } : Zedenverzwaring).drieJaar sr!"247" = true := by decide

/-- Wat art. 254a mogelijk maakt: ontzetting van de rechten onder 1°, 2° en 4°, en van het beroep waarin het misdrijf is begaan. -/
@[artikel "254a" 1, artikel "254a" 2]
def art254a_straffen (inBeroepBegaan : Bool) : Bijkomend := { rechten := rechten1_2_4, beroep := inBeroepBegaan }

/-- Art. 254a: de bijkomende straffen bij art. 240 tot en met 253. -/
@[artikel "254a" 1, artikel "254a" 2]
def art254a_bijkomend (a : Artikelnr) (inBeroepBegaan : Bool) : Bijkomend :=
  if srs!"240 t/m 253".bevat a then art254a_straffen inBeroepBegaan else {}

/-- **De handelaar in kindersekspoppen houdt zijn winkel.** Art. 254a stopt bij art. 253, terwijl art. 253a er op 1 januari 2025 achter kwam. Voor
de gewoonte (art. 254 lid 1 onder c) is art. 253a wel genoemd. -/
theorem art254a_zonder253a : art254a_bijkomend sr!"253a" true = {} ∧ (art254a_bijkomend sr!"252" true).beroep = true ∧
    ({ beroepOfGewoonte := true } : Zedenverzwaring).drieJaar sr!"253a" = true := by decide

/-! ## Art. 254b–254d: schennis, beeldmisbruik en dieren -/

/-- Art. 254b: schennis van de eerbaarheid. -/
@[artikel "254b"]
def art254b : Strafbepaling := strafbaar sr!"254b" 0 (gevangenisOfBoete (maand 6) .derde)
/-- Art. 254b: in het openbaar, of op een niet openbare plaats waar iemand zijns ondanks bij is. -/
@[artikel "254b"]
def art254b_vervuld (opzettelijkAanstotelijk inHetOpenbaar anderZijnsOndanksAanwezig : Bool) : Bool :=
  opzettelijkAanstotelijk && (inHetOpenbaar || anderZijnsOndanksAanwezig)

/-- Art. 254ba lid 1: een seksueel beeld van iemand maken, of zo'n beeld hebben. -/
@[artikel "254ba" 1]
def art254ba_lid1 : Strafbepaling := strafbaar sr!"254ba" 1 (gevangenisOfBoete (jaar 1) .vierde)
/-- Art. 254ba lid 2: zo'n beeld openbaar maken. -/
@[artikel "254ba" 2]
def art254ba_lid2 : Strafbepaling := strafbaar sr!"254ba" 2 (gevangenisOfBoete (jaar 2) .vierde)

/-- De feiten van art. 254ba. -/
@[artikel "254ba"]
structure Beeldmisbruik where
  weergave : Weergave := .beeld
  /-- Lid 1 onder a. -/
  opzettelijkEnWederrechtelijkGemaakt : Bool := false
  /-- Het beeld komt voort uit een feit van lid 1 onder a, en dat weet hij of moet hij redelijkerwijs vermoeden. -/
  kentStrafbareHerkomst : Bool := false
  /-- Lid 1 onder b. -/
  inBezit : Bool := false
  openbaarGemaakt : Bool := false
  /-- Lid 2 onder b: hij weet dat openbaarmaking nadelig voor de persoon kan zijn. -/
  weetNadeel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 254ba: welk lid geldt? -/
@[artikel "254ba" 1, artikel "254ba" 2]
def Beeldmisbruik.toepasselijk (f : Beeldmisbruik) : Option Strafbepaling :=
  if !f.weergave.visueel then none
  else if f.openbaarGemaakt && (f.kentStrafbareHerkomst || f.weetNadeel) then some art254ba_lid2
  else art254ba_lid1.als (f.opzettelijkEnWederrechtelijkGemaakt || (f.inBezit && f.kentStrafbareHerkomst))

/-- **Een met instemming gemaakte naaktfoto bewaren mag, hem na de breuk rondsturen niet.** -/
theorem wraakporno : ({ inBezit := true } : Beeldmisbruik).toepasselijk = none ∧
    ({ inBezit := true, openbaarGemaakt := true, weetNadeel := true } : Beeldmisbruik).toepasselijk = some art254ba_lid2 := by decide

/-- Art. 254c lid 1: een beeld van seks tussen mens en dier maken, verspreiden, tonen, in- of uitvoeren of bezitten. -/
@[artikel "254c" 1]
def art254c_lid1 : Strafbepaling := strafbaar sr!"254c" 1 (gevangenisOfBoete (maand 6) .derde)
/-- Art. 254c lid 2: daarvan een beroep of gewoonte maken. -/
@[artikel "254c" 2]
def art254c_lid2 : Strafbepaling := strafbaar sr!"254c" 2 (gevangenisOfBoete (jaar 1) .vierde)
/-- Art. 254d: seksuele handelingen met een dier verrichten, of een dier die laten verrichten of ondergaan. -/
@[artikel "254d"]
def art254d : Strafbepaling := strafbaar sr!"254d" 0 (gevangenisOfBoete (jaar 1 + maand 6) .vierde)
/-- Art. 254c en 254d: welke bepaling geldt? -/
@[artikel "254c" 1, artikel "254c" 2, artikel "254d"]
def dieren_toepasselijk (handeling : Verrichting) (beeld : Option Weergave) (beroepOfGewoonte : Bool) : Option Strafbepaling :=
  art254d.als handeling.geldt <|> (if beroepOfGewoonte then art254c_lid2 else art254c_lid1).als (beeld.any (·.visueel))

/-- **Het doen is drie keer zo zwaar bedreigd als het bekijken**, en telt ook als het dier zelf de handeling verricht. -/
theorem dieren_doenOfBekijken : dieren_toepasselijk .laatVerrichtenMetDader none false = some art254d ∧
    dieren_toepasselijk .geen (some .beeld) false = some art254c_lid1 ∧ art254d.gevangenis = 3 * art254c_lid1.gevangenis := by decide

/-! ## Titel XIV als geheel -/

/-- De strafbepalingen van titel XIV. -/
def titelXIV_bepalingen : List Strafbepaling :=
  [art240, art241_lid1, art241_lid2, art242, art243_lid1, art243_lid2, art245_lid1, art245_lid2, art246_lid1, art246_lid2, art247_lid1,
   art247_lid2, art248_lid1, art248_lid2, art249_lid1, art249_lid2, art250_lid1, art250_lid2, art250a, art251_lid1, art251_lid2, art252,
   art253, art253a, art254_lid3, art254b, art254ba_lid1, art254ba_lid2, art254c_lid1, art254c_lid2, art254d]

/-- Een `Boek2Artikel` als artikelnummer. -/
def Boek2Artikel.nr (a : Boek2Artikel) : Artikelnr :=
  let w (c : Char) := c.toNat - 'a'.toNat + 1
  ⟨a.nummer, 30 * (a.letter.map w).getD 0 + (a.tweedeLetter.map w).getD 0⟩

/-- De lijst `titelXIV`, waarmee de APV seksuele misdrijven herkent, bevat precies de artikelen met een strafbepaling. -/
theorem titelXIV_volledig :
    titelXIV_bepalingen.all (fun b => (titelXIV.map Boek2Artikel.nr).contains b.plaats.artikel) = true ∧
    titelXIV.all (fun a => (titelXIV_bepalingen.map (·.plaats.artikel)).contains a.nr) = true := by decide

/-- **Bijna geen seksueel misdrijf tegen een minderjarige verjaart nog.** Wel verjaren schuldaanranding (240), voorbereiding (250a), benaderen
(251), de kindersekspop (253a), schennis, beeldmisbruik en de misdrijven met dieren. -/
theorem zeden_verjaring :
    ((titelXIV_bepalingen.filter fun b => b.verjaring true != none).map (·.plaats.artikel)).eraseDups =
      [sr!"240", sr!"250a", sr!"251", sr!"253a", sr!"254b", sr!"254ba", sr!"254c", sr!"254d"] := by decide

end Wetgeving.WetboekVanStrafrecht
