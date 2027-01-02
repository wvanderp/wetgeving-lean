import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnrechtmatigeDaad
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbareOrde
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Zeden
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek3.VeiligheidEnOrde

/-!
# Heimelijk filmen en opnemen: één opname langs alle strafbepalingen

Bron: BWBR0001854, toestand 17 december 2026. <https://wetten.overheid.nl/BWBR0001854/2026-12-17>

Een film heeft beeld en geluid, en de wet behandelt die apart. Voor beeld telt de plaats van wie wordt gefilmd (art. 139f en 441b) en wat er te zien is (art. 252 en 254ba). Voor
geluid telt wie er opneemt (art. 139a, 139b en 139c). `Opname.strafbaar` loopt ze allemaal langs.

**Interpretatiekeuze: "een daartoe aangebracht technisch hulpmiddel" (art. 441b).** De memorie van toelichting (Kamerstukken II 2000/01, 27 732, nr. 3) zegt drie dingen: er is "een
extra activiteit" nodig, een camera "verstopt in een voorwerp, bijvoorbeeld een koffer" is "aangebracht in het voorwerp", en een camera die "rechtstreeks en openlijk met de hand"
wordt bediend is het niet. Over een camera die de fabriek in een pen of bril bouwt, zegt zij niets. Die twee lezingen staan in `Lezing441b`.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## De camera -/

/-- Waar de camera zit. -/
@[artikel "441b"]
inductive Cameraplaats where
  /-- Vast opgehangen of neergezet. -/
  | vast
  /-- Door de filmer zelf verstopt in een voorwerp, zoals een tas of koffer. -/
  | zelfVerstopt
  /-- Door de fabrikant ingebouwd in een gewoon voorwerp, zoals een pen, knoop of bril. -/
  | ingebouwd
  /-- Een telefoon of camera in de hand, zonder extra handeling om haar te verbergen. -/
  | inDeHand
  deriving DecidableEq, Repr

/-- Interpretatiekeuze: wanneer is een ingebouwde camera "aangebracht"? -/
inductive Lezing441b where
  /-- De camera zit in een voorwerp, dus zij is daarin aangebracht, door wie ook. -/
  | inVoorwerp
  /-- De filmer moet zelf een extra handeling verrichten; een pen uit de winkel gebruiken is dat niet. -/
  | eigenHandeling
  deriving DecidableEq, Repr

/-- Art. 441b: is de camera "aangebracht"? -/
@[artikel "441b"]
def Cameraplaats.aangebracht (l : Lezing441b) : Cameraplaats → Bool
  | .vast | .zelfVerstopt => true
  | .ingebouwd => l == .inVoorwerp
  | .inDeHand => false

/-- Waar de gefilmde persoon is (art. 139f en 441b). Waar de camera staat, telt niet. -/
@[artikel "139f", artikel "441b"]
inductive Verblijfplaats where
  | woning
  /-- Een andere plaats waar het publiek niet mag komen, zoals een kantoor, een repetitielokaal of een tuin. -/
  | besloten
  | publiek
  /-- Een pashokje of kleedhokje in een winkel, zwembad of sporthal. Volgens de memorie van toelichting is het besloten zolang iemand het gebruikt. -/
  | kleedhok (inGebruik : Bool)
  deriving DecidableEq, Repr

@[artikel "139f", artikel "441b"]
def Verblijfplaats.openbaar : Verblijfplaats → Bool
  | .publiek => true
  | .kleedhok g => !g
  | .woning | .besloten => false

/-! ## Beeld en geluid -/

/-- Beeld van een persoon. -/
@[artikel "139f", artikel "441b", artikel "254ba" 1, artikel "252"]
structure Beeld where
  plaats : Verblijfplaats
  camera : Cameraplaats
  /-- "op duidelijke wijze kenbaar gemaakt": zichtbaar, aangekondigd of met een bord ter plaatse. -/
  kenbaar : Bool := false
  /-- Het is de filmer om personen te doen, niet om het straatbeeld. Art. 441b zegt "daartoe", art. 139f "opzettelijk". -/
  gerichtOpPersonen : Bool := true
  /-- Zonder recht of goede reden (open norm); bij een journalist zie `nieuwsgaring_rechtmatig`. -/
  wederrechtelijk : Bool := true
  /-- Van seksuele aard (open norm). -/
  seksueel : Bool := false
  kennelijkOnder18 : Bool := false
  deriving DecidableEq, Repr

/-- Geluid van een gesprek. -/
@[artikel "139a", artikel "139b", artikel "139c"]
structure Geluid where
  rol : Gespreksrol
  /-- In een woning, besloten lokaal of erf (art. 139a). -/
  besloten : Bool
  /-- Via telefoon of internet: dan geldt art. 139c. -/
  telefoon : Bool := false
  heimelijk : Bool := true
  /-- Art. 139a lid 2 onder 2°: zichtbare apparatuur die er is op gezag van wie de ruimte gebruikt. -/
  opGezagGebruiker : Bool := false
  /-- Art. 139c lid 2 onder 2°: opgenomen door of voor de houder van de aansluiting. -/
  aansluitingVanOpnemer : Bool := false
  kennelijkMisbruik : Bool := false
  /-- Art. 139c: "wederrechtelijk" (open norm). -/
  wederrechtelijk : Bool := true
  deriving DecidableEq, Repr

structure Opname where
  beeld : Option Beeld := none
  geluid : Option Geluid := none
  deriving DecidableEq, Repr

/-- De strafbepalingen die het maken van dit beeld vervult. -/
@[artikel "139f", artikel "441b", artikel "254ba" 1, artikel "252"]
def Beeld.strafbaar (l : Lezing441b) (b : Beeld) : List Strafbepaling :=
  (art139f.als (art139f_vervuld (!b.kenbaar) (b.gerichtOpPersonen && b.wederrechtelijk) (!b.plaats.openbaar) true)).toList ++
  (art441b.als (art441b_vervuld (b.camera.aangebracht l && b.gerichtOpPersonen) b.kenbaar b.plaats.openbaar b.wederrechtelijk true)).toList ++
  (Beeldmisbruik.toepasselijk { opzettelijkEnWederrechtelijkGemaakt := b.seksueel && b.gerichtOpPersonen && b.wederrechtelijk }).toList ++
  (art252.als (art252_vervuld .beeld b.seksueel b.kennelijkOnder18 true b.gerichtOpPersonen)).toList

/-- De strafbepalingen die het opnemen van dit geluid vervult. Wat langs een telefoonlijn gaat, is voor een deelnemer bestemd en voor een ander niet, ook niet als die in
opdracht van een deelnemer opneemt. -/
@[artikel "139a", artikel "139b", artikel "139c"]
def Geluid.strafbaar (g : Geluid) : List Strafbepaling :=
  (gesprek_toepasselijk g.besloten true true g.heimelijk false true g.rol
    { telecomOfComputer := g.telefoon, zichtbaarOpGezag := !g.heimelijk && g.opGezagGebruiker, kennelijkMisbruik := g.kennelijkMisbruik }).toList ++
  (art139c.als (g.telefoon && art139c_vervuld g.wederrechtelijk true (g.rol != .deelnemer)
    (if g.aansluitingVanOpnemer then .gerechtigdeAansluiting g.kennelijkMisbruik else .geen))).toList

@[artikel "139a", artikel "139b", artikel "139c", artikel "139f", artikel "441b", artikel "254ba" 1, artikel "252"]
def Opname.strafbaar (l : Lezing441b) (o : Opname) : List Strafbepaling :=
  o.beeld.elim [] (·.strafbaar l) ++ o.geluid.elim [] (·.strafbaar)

/-- De opname als onrechtmatige daad (art. 6:162 lid 2 BW): een strafbare opname is in strijd met een wettelijke plicht. Ook zonder strafbaar feit kan zij inbreuk maken op de
persoonlijke levenssfeer. -/
def Opname.gedraging (l : Lezing441b) (o : Opname) (inbreukLevenssfeer rechtvaardiging : Bool) : BurgerlijkWetboek.Gedraging where
  inbreukOpRecht := inbreukLevenssfeer
  strijdMetWettelijkePlicht := !(o.strafbaar l).isEmpty
  rechtvaardigingsgrond := rechtvaardiging

/-- Wanneer een journalist met een verborgen camera niet wederrechtelijk handelt: de drie vragen uit de memorie van toelichting bij art. 441b. Is het onderwerp belangrijk genoeg, kan het
niet anders, en blijft de inbreuk zo klein mogelijk? De rechter houdt het laatste woord. -/
@[artikel "139f", artikel "441b"]
def nieuwsgaring_rechtmatig (onderwerpWeegtOp geenAndereWeg inbreukBeperkt : Bool) : Bool := onderwerpWeegtOp && geenAndereWeg && inbreukBeperkt

/-! ## Wat daaruit volgt -/

/-- **Wie duidelijk laat merken dat hij filmt, filmt niet heimelijk.** Waar hij ook filmt en hoe de camera ook is verstopt: art. 139f en 441b vallen weg. Wat overblijft, is seksueel beeld. -/
theorem kenbaar_nietHeimelijk (l : Lezing441b) (b : Beeld) (h : b.kenbaar = true) (hs : b.seksueel = false) : b.strafbaar l = [] := by
  simp [Beeld.strafbaar, art139f_vervuld, art441b_vervuld, art252_vervuld, Beeldmisbruik.toepasselijk, Weergave.visueel, Strafbepaling.als, h, hs]

/-- **Seksueel beeld tegen iemands wil is altijd strafbaar**, ook met een camera in het volle zicht. Art. 254ba vraagt niet dat het heimelijk is. -/
theorem seksueel_ookOpenlijk (l : Lezing441b) (b : Beeld) (hs : b.seksueel = true) (hg : b.gerichtOpPersonen = true) (hw : b.wederrechtelijk = true) :
    art254ba_lid1 ∈ b.strafbaar l := by
  simp [Beeld.strafbaar, Beeldmisbruik.toepasselijk, Weergave.visueel, Strafbepaling.als, hs, hg, hw]

/-- **Wie het straatbeeld filmt, is niet strafbaar om wie er toevallig doorheen loopt**, ook niet met een verborgen camera. -/
theorem straatbeeld_vrij (l : Lezing441b) (b : Beeld) (h : b.gerichtOpPersonen = false) : b.strafbaar l = [] := by
  simp [Beeld.strafbaar, art139f_vervuld, art441b_vervuld, art252_vervuld, Beeldmisbruik.toepasselijk, Strafbepaling.als, h]

/-- **Alleen voor een ingebouwde camera op een openbare plaats maakt de lezing uit.** Dat is precies het geval van de spionagepen en de slimme bril. -/
theorem lezing_maaktUit (b : Beeld) (h : b.strafbaar .inVoorwerp ≠ b.strafbaar .eigenHandeling) : b.camera = .ingebouwd ∧ b.plaats.openbaar = true := by
  obtain ⟨p, c, k, g, w, s, o⟩ := b
  constructor
  · cases c <;> first | rfl | exact absurd rfl h
  · cases hp : p.openbaar with
    | true => rfl
    | false => exact absurd (by simp [Beeld.strafbaar, art441b_vervuld, hp]) h

/-- **Een telefoon in de hand valt op straat buiten art. 441b, in een woning niet buiten art. 139f.** Dat artikel vraagt niet dat de camera is aangebracht. -/
theorem telefoon_straatOfWoning (l : Lezing441b) : ({ plaats := .publiek, camera := .inDeHand } : Beeld).strafbaar l = [] ∧
    ({ plaats := .woning, camera := .inDeHand } : Beeld).strafbaar l = [art139f] := by cases l <;> decide

/-- **Je mag je eigen gesprek thuis stiekem opnemen, maar de ander niet stiekem filmen.** Voor geluid is meepraten genoeg, voor beeld niet. -/
theorem geluidWel_beeldNiet (l : Lezing441b) (c : Cameraplaats) (g : Geluid) (h : g.rol = .deelnemer) :
    ({ geluid := some g } : Opname).strafbaar l = [] ∧
    ({ geluid := some g, beeld := some { plaats := .woning, camera := c } } : Opname).strafbaar l = [art139f] := by
  have hg : g.strafbaar = [] := by
    obtain ⟨r, be, t, he, og, av, m, w⟩ := g
    subst h
    cases be <;> simp [Geluid.strafbaar, gesprek_toepasselijk, Gespreksrol.verboden, art139c_vervuld, Strafbepaling.als]
  constructor
  · simp [Opname.strafbaar, hg]
  · simp only [Opname.strafbaar, Option.elim, hg, List.append_nil]; cases l <;> cases c <;> decide

/-- **Zeggen dat je opneemt is in een besloten ruimte niet genoeg voor een buitenstaander.** Op straat wel: art. 139b vraagt heimelijkheid, art. 139a niet. Binnen moet ook wie de ruimte
gebruikt het goedvinden. -/
theorem aankondigen_geluid : ({ rol := .buitenstaander, besloten := true, heimelijk := false } : Geluid).strafbaar = [art139a] ∧
    ({ rol := .buitenstaander, besloten := true, heimelijk := false, opGezagGebruiker := true } : Geluid).strafbaar = [] ∧
    ({ rol := .buitenstaander, besloten := false, heimelijk := false } : Geluid).strafbaar = [] ∧
    ({ rol := .buitenstaander, besloten := false } : Geluid).strafbaar = [art139b] := by decide

/-- **Een vriend mag in jouw opdracht een gesprek aan tafel opnemen, maar voor je telefoongesprek staat die uitzondering er niet.** Art. 139c noemt de houder van de aansluiting, niet de
deelnemer. Dan moet de rechter het oplossen met "wederrechtelijk". -/
theorem opdracht_kloof : ({ rol := .inOpdrachtVanDeelnemer, besloten := true } : Geluid).strafbaar = [] ∧
    ({ rol := .inOpdrachtVanDeelnemer, besloten := true, telefoon := true } : Geluid).strafbaar = [art139c] ∧
    ({ rol := .inOpdrachtVanDeelnemer, besloten := true, telefoon := true, aansluitingVanOpnemer := true } : Geluid).strafbaar = [] ∧
    ({ rol := .inOpdrachtVanDeelnemer, besloten := true, telefoon := true, wederrechtelijk := false } : Geluid).strafbaar = [] := by decide

/-- **Een strafbare opname is ook onrechtmatig, tenzij er een goede reden was**; en een opname die niet strafbaar is, kan dat toch zijn. -/
theorem strafbaar_onrechtmatig (l : Lezing441b) (o : Opname) (i r : Bool) (h : o.strafbaar l ≠ []) :
    BurgerlijkWetboek.art6_162_lid2_onrechtmatig (o.gedraging l i r) = !r ∧
    BurgerlijkWetboek.art6_162_lid2_onrechtmatig (({} : Opname).gedraging l true false) = true := by
  refine ⟨?_, rfl⟩
  cases hs : o.strafbaar l with
  | nil => exact absurd hs h
  | cons a t => simp [BurgerlijkWetboek.art6_162_lid2_onrechtmatig, Opname.gedraging, hs]

/-- **Een journalist moet op alle drie de vragen ja kunnen zeggen.** -/
theorem nieuwsgaring_alleDrie (a b c : Bool) : nieuwsgaring_rechtmatig a b c = true ↔ a = true ∧ b = true ∧ c = true := by
  cases a <;> cases b <;> cases c <;> decide

end Wetgeving.WetboekVanStrafrecht
