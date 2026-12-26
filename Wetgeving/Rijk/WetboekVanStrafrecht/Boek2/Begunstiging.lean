import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbareOrde
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Vermogen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Vernieling

/-!
# Wetboek van Strafrecht, Boek 2, titel XXX, XXXA en XXXI: begunstiging, witwassen en financieren van terrorisme (art. 416–421)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

Art. 422 en 423 zijn vervallen.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Titel XXX: heling, uitgever en drukker -/

/-- Art. 416 lid 1: opzetheling, met het onderdeel (1 voor a, 2 voor b). -/
@[artikel "416" 1]
def art416_lid1 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"416" 1 (gevangenisOfBoete (jaar 4) .vijfde) onderdeel
/-- Art. 416 lid 2: voordeel trekken uit de opbrengst. -/
@[artikel "416" 2]
def art416_lid2 : Strafbepaling := strafbaar sr!"416" 2 (art416_lid1 1).straf
/-- Art. 417: gewoonteheling. -/
@[artikel "417"]
def art417 : Strafbepaling := strafbaar sr!"417" 0 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 417bis lid 1: schuldheling, met het onderdeel. -/
@[artikel "417bis" 1]
def art417bis_lid1 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"417bis" 1 (gevangenisOfBoete (jaar 1) .vijfde) onderdeel
/-- Art. 417bis lid 2: voordeel trekken uit de opbrengst. -/
@[artikel "417bis" 2]
def art417bis_lid2 : Strafbepaling := strafbaar sr!"417bis" 2 (art417bis_lid1 1).straf

/-- Wat iemand van de criminele herkomst weet. -/
@[artikel "416", artikel "417bis", artikel "420bis", artikel "420quater"]
inductive Wetenschap where
  | weet
  /-- Moet het redelijkerwijs vermoeden. -/
  | moetVermoeden
  | niets
  deriving DecidableEq, Repr

/-- Omgang met een goed of voorwerp dat door misdrijf is verkregen. -/
@[artikel "416", artikel "417", artikel "417bis"]
structure Helingfeiten where
  /-- Wetenschap bij het verwerven, het voorhanden krijgen of het vestigen van een recht. -/
  bijVerkrijging : Wetenschap
  /-- Wetenschap op het moment dat hij het goed voorhanden heeft of overdraagt. -/
  later : Wetenschap
  /-- Verworven, voorhanden of overgedragen, of een recht erop gevestigd of overgedragen. -/
  omgang : Bool := true
  winstbejag : Bool := false
  voordeelUitOpbrengst : Bool := false
  gewoonte : Bool := false
  deriving DecidableEq, Repr

/-- Art. 416–417bis: welke bepaling geldt? Onder a telt wat hij wist bij de verkrijging; onder b, bij winstbejag, wat hij later
wist. Een gewoonte verzwaart alleen de opzetheling. -/
@[artikel "416" 1, artikel "416" 2, artikel "417", artikel "417bis" 1, artikel "417bis" 2]
def Helingfeiten.toepasselijk (f : Helingfeiten) : Option Strafbepaling :=
  let opzetheling := (art416_lid1 1).als (f.omgang && f.bijVerkrijging == .weet) <|>
    (art416_lid1 2).als (f.omgang && f.winstbejag && f.later == .weet) <|> art416_lid2.als (f.voordeelUitOpbrengst && f.later == .weet)
  (if f.gewoonte then opzetheling.map fun _ => art417 else opzetheling) <|>
    (art417bis_lid1 1).als (f.omgang && f.bijVerkrijging == .moetVermoeden) <|>
    (art417bis_lid1 2).als (f.omgang && f.winstbejag && f.later == .moetVermoeden) <|>
    art417bis_lid2.als (f.voordeelUitOpbrengst && f.later == .moetVermoeden)

/-- Art. 417ter: ontzetting bij heling. -/
@[artikel "417ter"]
def art417ter_bijkomend : Bijkomend := { rechten := rechten1_2_4, beroep := true }

/-- Art. 418: uitgeven van een strafbaar geschrift. -/
@[artikel "418"]
def art418 (onderdeel : Nat) : Strafbepaling :=
  strafbaar sr!"418" 0 { gevangenisOfBoete (jaar 1) .derde with hechtenis := some (.maanden 12) } onderdeel
/-- Art. 419: drukken van een strafbaar geschrift. -/
@[artikel "419"]
def art419 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"419" 0 (art418 1).straf onderdeel

/-- Art. 418–420: welke bepaling geldt voor de uitgever of drukker? `onbekend`: de dader (bij de drukker: de opdrachtgever) is niet
bekend en ook niet op de eerste aanmaning van de rechter-commissaris bekendgemaakt. `nietVervolgbaar`: de uitgever of drukker wist
of moest verwachten dat die bij de uitgave niet vervolgbaar was of buiten het Rijk in Europa woonde.

Interpretatiekeuze: elk van beide onderdelen is genoeg. De wet zet geen "of" ertussen; leest men ze als samen vereist, dan is de
bepaling bijna leeg, omdat men van een onbekende dader zelden de vestigingsplaats kan voorzien. -/
@[artikel "418", artikel "419", artikel "420"]
def drukpers_toepasselijk (drukker strafbareAard onbekend nietVervolgbaar klachtmisdrijf klacht : Bool) : Option Strafbepaling :=
  let art (n : Nat) := if drukker then art419 n else art418 n
  ((art 1).als onbekend <|> (art 2).als nietVervolgbaar).bind (·.als (strafbareAard && (!klachtmisdrijf || klacht)))

/-- **De naam noemen kan de uitgever redden, tenzij de schrijver onbereikbaar was.** Bekendmaking neemt onder 1° weg, maar niet
onder 2°. -/
theorem uitgever_bekendmaking (d : Bool) : drukpers_toepasselijk d true false false false false = none ∧
    (drukpers_toepasselijk d true false true false false).isSome = true := by cases d <;> decide

/-- De strafbepalingen van titel XXX. -/
def titelXXX : List Strafbepaling :=
  [art416_lid1 1, art416_lid1 2, art416_lid2, art417, art417bis_lid1 1, art417bis_lid1 2, art417bis_lid2, art418 1, art418 2, art419 1,
   art419 2]

/-! ## Titel XXXA: witwassen -/

/-- Art. 420bis: witwassen; onderdeel 1 (a) verhullen, 2 (b) verwerven, voorhanden hebben, overdragen, omzetten of gebruiken. -/
@[artikel "420bis" 1]
def art420bis (onderdeel : Nat) : Strafbepaling := strafbaar sr!"420bis" 1 (gevangenisOfBoete (jaar 6) .vijfde) onderdeel
/-- Art. 420bis.1: eenvoudig witwassen. -/
@[artikel "420bis.1"]
def art420bis1 : Strafbepaling := strafbaar sr!"420bis.1" 0 (gevangenisOfBoete (maand 6) .vijfde)
/-- Art. 420ter: gewoontewitwassen (lid 1) of witwassen in beroep of bedrijf (lid 2). -/
@[artikel "420ter" 1, artikel "420ter" 2]
def art420ter (lid : Nat) : Strafbepaling := strafbaar sr!"420ter" lid (gevangenisOfBoete (jaar 8) .vijfde)
/-- Art. 420quater: schuldwitwassen. -/
@[artikel "420quater" 1]
def art420quater (onderdeel : Nat) : Strafbepaling := strafbaar sr!"420quater" 1 (gevangenisOfBoete (jaar 2) .vijfde) onderdeel
/-- Art. 420quater.1: eenvoudig schuldwitwassen. -/
@[artikel "420quater.1"]
def art420quater1 : Strafbepaling := strafbaar sr!"420quater.1" 0 (gevangenisOfBoete (maand 3) .vijfde)

/-- Omgang met een voorwerp, een zaak of vermogensrecht, dat onmiddellijk of middellijk uit een misdrijf komt. -/
@[artikel "420bis" 1, artikel "420bis" 2, artikel "420quater" 1, artikel "420quater" 2]
structure Witwasfeiten where
  wetenschap : Wetenschap
  /-- De aard, herkomst, vindplaats, vervreemding, verplaatsing of rechthebbende verborgen of verhuld. -/
  verhuld : Bool := false
  verworvenOfVoorhanden : Bool := false
  overgedragenOmgezetOfGebruikt : Bool := false
  /-- Onmiddellijk uit een misdrijf dat hij zelf pleegde. -/
  uitEigenMisdrijf : Bool := false
  gewoonte : Bool := false
  beroepOfBedrijf : Bool := false
  deriving DecidableEq, Repr

/-- Bestaat het feit alleen uit verwerven of voorhanden hebben van de opbrengst van een eigen misdrijf? -/
@[artikel "420bis.1", artikel "420quater.1"]
def Witwasfeiten.eenvoudig (f : Witwasfeiten) : Bool :=
  f.uitEigenMisdrijf && f.verworvenOfVoorhanden && !f.verhuld && !f.overgedragenOmgezetOfGebruikt

/-- Art. 420bis–420quater.1: welke bepaling geldt? Eenvoudig witwassen gaat voor een gewoonte of beroep: art. 420bis.1 stelt voor
dit feit een eigen straf. Interpretatiekeuze: art. 420ter kan ook zo worden gelezen dat het eenvoudig witwassen omvat, dat
immers "witwassen" heet; dan wordt zes maanden bij een gewoonte acht jaar. -/
@[artikel "420bis" 1, artikel "420bis.1", artikel "420ter" 1, artikel "420ter" 2, artikel "420quater" 1, artikel "420quater.1"]
def Witwasfeiten.toepasselijk (f : Witwasfeiten) : Option Strafbepaling :=
  let onderdeel := if f.verhuld then 1 else 2
  let feit := f.verhuld || f.verworvenOfVoorhanden || f.overgedragenOmgezetOfGebruikt
  match f.wetenschap with
  | .niets => none
  | .moetVermoeden => (if f.eenvoudig then art420quater1 else art420quater onderdeel).als feit
  | .weet => (if f.eenvoudig then art420bis1 else if f.gewoonte then art420ter 1 else if f.beroepOfBedrijf then art420ter 2
      else art420bis onderdeel).als feit

/-- Dezelfde gedraging van een heler, bekeken als witwassen: een door misdrijf verkregen goed is een voorwerp uit misdrijf. -/
def Helingfeiten.alsWitwassen (f : Helingfeiten) : Witwasfeiten :=
  { wetenschap := f.later, verworvenOfVoorhanden := f.omgang, gewoonte := f.gewoonte }

/-- **Wie een gestolen goed van een ander onder zich heeft, is altijd ook witwasser, met een zwaardere straf.** Opzetheling kost
vier jaar, hetzelfde voorhanden hebben onder art. 420bis zes. Bij schuld is het verschil één tegen twee jaar. De lichtere
helingartikelen beperken de keuze van het openbaar ministerie niet, tenzij men ze als bijzondere bepaling leest. -/
theorem heling_ingehaald (f : Helingfeiten) (ho : f.omgang = true) (hw : f.later = .weet) :
    ∃ b, f.alsWitwassen.toepasselijk = some b ∧ (f.toepasselijk.map (·.gevangenis)).getD 0 < b.gevangenis := by
  obtain ⟨v, l, o, w, u, g⟩ := f
  simp only at ho hw; subst ho hw
  cases v <;> cases w <;> cases u <;> cases g <;> first
    | exact ⟨art420bis 2, by decide, by decide⟩
    | exact ⟨art420ter 1, by decide, by decide⟩

/-- **Wie pas later ontdekt dat iets gestolen is, is geen heler maar wel witwasser.** Zonder winstbejag telt voor heling alleen de
wetenschap bij de verkrijging. Art. 420bis kijkt naar het moment van voorhanden hebben: zes jaar voor wie het goed houdt. -/
theorem heling_latereOntdekking (f : Helingfeiten) (h : f.bijVerkrijging = .niets) (hw : f.winstbejag = false)
    (hv : f.voordeelUitOpbrengst = false) (ho : f.omgang = true) (hl : f.later = .weet) (hg : f.gewoonte = false) :
    f.toepasselijk = none ∧ f.alsWitwassen.toepasselijk = some (art420bis 2) := by
  obtain ⟨v, l, o, w, u, g⟩ := f
  simp only at h hw hv ho hl hg; subst h hw hv ho hl hg
  decide

/-- **Een dief die zijn buit houdt krijgt zes maanden erbij, een dief die hem uitgeeft zes jaar.** Gebruiken, omzetten of
overdragen valt buiten het eenvoudige witwassen. Voor gebruik van de eigen buit staat dus meer dan voor de diefstal zelf. -/
theorem witwassen_eigenBuit :
    ({ wetenschap := .weet, verworvenOfVoorhanden := true, uitEigenMisdrijf := true } : Witwasfeiten).toepasselijk = some art420bis1 ∧
    ({ wetenschap := .weet, verworvenOfVoorhanden := true, overgedragenOmgezetOfGebruikt := true, uitEigenMisdrijf := true } :
      Witwasfeiten).toepasselijk = some (art420bis 2) ∧ art310.gevangenis < (art420bis 2).gevangenis := by decide

/-- **Eenvoudig witwassen verschilt in celstraf twaalf keer van gewoon witwassen, in boete niet meer.** Sinds 1 januari 2026 staat overal in de
titel de vijfde categorie. Zo opent ook het bewaren van eigen buit de ruime ontneming van art. 36e lid 3. -/
theorem witwassen_boete : (art420bis 2).gevangenis = 12 * art420bis1.gevangenis ∧ (art420bis 2).straf.geldboete = art420bis1.straf.geldboete ∧
    art36e_mogelijk true true .misdrijf art420bis1.straf (.aannemelijk true) = true ∧
    art36e_mogelijk true true .misdrijf art420quater1.straf (.aannemelijk true) = true := by decide

/-- Art. 420quinquies: ontzetting bij witwassen. -/
@[artikel "420quinquies"]
def art420quinquies_bijkomend : Bijkomend := { rechten := rechten1_2_4, beroep := true }

/-- De strafbepalingen van titel XXXA. -/
def titelXXXA : List Strafbepaling :=
  [art420bis 1, art420bis 2, art420bis1, art420ter 1, art420ter 2, art420quater 1, art420quater 2, art420quater1]

/-! ## Titel XXXI: financieren van terrorisme -/

/-- Art. 421: financieren van terrorisme (a) of van een van de misdrijven onder b. -/
@[artikel "421" 1]
def art421 (onderdeel : Nat) : Strafbepaling := strafbaar sr!"421" 1 (gevangenisOfBoete (jaar 8) .vijfde) onderdeel

/-- De voorwaarden waaronder art. 421 lid 1 onder b een misdrijf noemt. -/
@[artikel "421" 1]
structure Financieringsdoel where
  /-- Het misdrijf waarvoor het geld is. -/
  misdrijf : Wetsplaats
  /-- Het misdrijf of oogmerk is terroristisch, of het misdrijf bereidt een terroristisch misdrijf voor (onder a). -/
  oogmerk : Oogmerk := {}
  /-- Tegen een internationaal beschermd persoon of beschermde goederen (eerste streepje). -/
  tegenBeschermdPersoon : Bool := false
  /-- Opzettelijk en wederrechtelijk handelen met kernmateriaal (tweede streepje). -/
  kernmateriaal : Bool := false
  /-- Een springstof laten ontploffen of een voorwerp laten inwerken, met te duchten levensgevaar, gevaar voor zwaar letsel of
  aanzienlijke materiële schade (vierde streepje). -/
  springstofOfVerspreiding : Bool := false
  deriving DecidableEq, Repr

/-- Art. 421 lid 1 onder b: noemt het artikel het misdrijf? Voor art. 79 en 80 van de Kernenergiewet, die het ook noemt, is er geen
plaats in dit wetboek. -/
@[artikel "421" 1]
def Financieringsdoel.onderB (d : Financieringsdoel) : Bool :=
  let a := d.misdrijf.artikel
  (srs!"117 t/m 117b, 285".bevat a && d.tegenBeschermdPersoon) ||
    (srs!"161quater, 173a, 284a, 140, 157, 225, 310 t/m 312, 317, 318, 321, 322, 326".bevat a && d.kernmateriaal) ||
    srs!"162, 162a, 166, 168, 282a, 352, 385a t/m 385d".bevat a ||
    (srs!"92 t/m 96, 108, 115, 121 t/m 123, 140, 157, 161, 161bis, 161sexies, 164, 170, 172, 287, 288, 289".bevat a &&
      d.springstofOfVerspreiding)

/-- Art. 421: welk onderdeel geldt? Voldoende is dat iemand zich of een ander opzettelijk middelen of inlichtingen verschaft, of
voorwerpen (alle zaken en vermogensrechten, lid 2) verzamelt, verwerft, voorhanden heeft of verschaft, die dienen voor geldelijke
steun. -/
@[artikel "421" 1, artikel "421" 2]
def art421_toepasselijk (opzettelijkVerschaftOfVerzameld voorGeldelijkeSteun : Bool) (d : Financieringsdoel) : Option Strafbepaling :=
  ((art421 1).als (d.misdrijf.terroristischOfVoorbereidend d.oogmerk) <|> (art421 2).als d.onderB).bind
    (·.als (opzettelijkVerschaftOfVerzameld && voorGeldelijkeSteun))

/-- **Vernieling van een gebouw betalen kost twee keer zoveel als het zelf doen, ook zonder terrorisme.** Art. 421 lid 1 onder b
noemt art. 352 zonder voorwaarde. Op de vernieling staat vier jaar, op de financiering acht. Het feit heet dan
toch "financieren van terrorisme". -/
theorem art421_vernieling : art421_toepasselijk true true { misdrijf := art352.plaats } = some (art421 2) ∧
    (art421 2).gevangenis = 2 * art352.gevangenis := by decide

/-- **Geld voor een deelnemer aan een terroristische organisatie valt onder onderdeel a zonder dat het oogmerk ter sprake komt.**
Art. 140a is uit zichzelf een terroristisch misdrijf (art. 83 onder 3°). De straf is lichter dan voor deelneming zelf, waaronder
art. 140a geldelijke steun ook begrijpt. -/
theorem art421_naast140a (o : Oogmerk) : art421_toepasselijk true true { misdrijf := { artikel := sr!"140a", lid := 1 }, oogmerk := o } =
    some (art421 1) := by
  have h : ({ artikel := sr!"140a", lid := 1 } : Wetsplaats).terroristischOfVoorbereidend o = true := by
    simp [Wetsplaats.terroristischOfVoorbereidend, terroristischMisdrijf,
      show art83_3 { artikel := sr!"140a", lid := 1 } = true by decide]
  simp [art421_toepasselijk, h, Strafbepaling.als]

/-- De strafbepalingen van titel XXXI. -/
def titelXXXI : List Strafbepaling := [art421 1, art421 2]

end Wetgeving.WetboekVanStrafrecht
