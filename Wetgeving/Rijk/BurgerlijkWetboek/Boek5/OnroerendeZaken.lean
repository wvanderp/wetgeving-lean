import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.OpenbareRegisters
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.RoerendeZaken

/-!
# Burgerlijk Wetboek Boek 5, titel 3: eigendom van onroerende zaken (art. 5:20 lid 2 en 5:21–5:28)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

Wat de eigendom van de grond omvat (art. 5:20 lid 1) staat in `Rechten.lean`. De grens langs water en duin staat in `Oeverlijn.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Netten (art. 5:20 lid 2) -/

/-- Een kabel of leiding in, op of boven andermans grond (art. 5:20 lid 2). -/
@[artikel "5:20" 2]
structure Leidingnet where
  aanlegger : String
  /-- Bestemd voor transport van stoffen, energie of informatie. -/
  voorTransport : Bool := true
  /-- De aanlegger mocht het net hier aanleggen. -/
  bevoegdAangelegd : Bool
  rechtsopvolger : Option String := none
  deriving DecidableEq, Repr

/-- De uitzondering van lid 2 geldt, zodat de wet "anders bepaalt" in de zin van lid 1. -/
@[artikel "5:20" 2]
def Leidingnet.eigenNet (n : Leidingnet) : Bool := n.voorTransport && n.bevoegdAangelegd

/-- Art. 5:20 lid 1 onder e en lid 2: van wie is het net dat duurzaam in de grond ligt? -/
@[artikel "5:20" 1, artikel "5:20" 2]
def Leidingnet.eigenaar (n : Leidingnet) (grondeigenaar : String) : String :=
  if art5_20_lid1_vanGrondeigenaar n.eigenNet (.gebouwOfWerk true false) then grondeigenaar else n.rechtsopvolger.getD n.aanlegger

/-- **Glasvezel in de tuin is van het netwerkbedrijf, maar alleen als dat mocht graven.** Zonder bevoegdheid wordt de kabel van de tuineigenaar. De aanleg is in te schrijven (art. 3:17 lid 1 onder k). -/
theorem art5_20_glasvezel (o : Option String) : Leidingnet.eigenaar { aanlegger := "netbedrijf", bevoegdAangelegd := true, rechtsopvolger := o } "tuin" = o.getD "netbedrijf" ∧
    Leidingnet.eigenaar { aanlegger := "netbedrijf", bevoegdAangelegd := false, rechtsopvolger := o } "tuin" = "tuin" ∧
    InschrijfbaarFeit.aanlegOfVerwijderingNet.inschrijfbaar false = true := ⟨rfl, rfl, rfl⟩

/-! ## Boven en onder de grond, en eroverheen lopen (art. 5:21–5:23) -/

/-- Hoe een ander de ruimte boven of onder de grond gebruikt (art. 5:21). -/
@[artikel "5:21" 1, artikel "5:21" 2, artikel "5:21" 3]
inductive Ruimtegebruik where
  /-- `eigenaarHeeftBelang`: het is niet zo hoog of diep dat de eigenaar geen belang heeft om zich te verzetten. -/
  | bovenOfOnder (eigenaarHeeftBelang : Bool)
  /-- Vliegen valt buiten het artikel (lid 3); `volgensLuchtvaartregels`: wat de luchtvaartwetgeving zegt. -/
  | vliegen (volgensLuchtvaartregels : Bool)
  deriving DecidableEq, Repr

/-- Art. 5:21: mag een ander dit zonder toestemming? In beginsel is de ruimte van de eigenaar (lid 1). -/
@[artikel "5:21" 1, artikel "5:21" 2, artikel "5:21" 3]
def Ruimtegebruik.magAnder : Ruimtegebruik → Bool
  | .bovenOfOnder belang => !belang
  | .vliegen regels => regels

vereist WetLuchtvaart art "5.5" voor Ruimtegebruik.magAnder omdat "art. 5:21 lid 3: de bevoegdheid tot vliegen"

/-- **De metro op dertig meter diepte mag, de hijskraan die over de tuin zwaait niet.** Tegen een vliegtuig helpt geen beroep op belang: daar beslist de luchtvaartwetgeving, ook als het laag overkomt. -/
theorem art5_21_metroEnKraan : (Ruimtegebruik.bovenOfOnder false).magAnder = true ∧ (Ruimtegebruik.bovenOfOnder true).magAnder = false ∧
    ∀ b, (Ruimtegebruik.vliegen b).magAnder = b := ⟨rfl, rfl, fun _ => rfl⟩

/-- Een erf waar iemand overheen wil lopen (art. 5:22). -/
@[artikel "5:22"]
structure Erftoegang where
  afgesloten : Bool := false
  schadeOfHinderMogelijk : Bool := false
  /-- Op duidelijke wijze kenbaar gemaakt dat het verboden is, bijvoorbeeld met een bord. -/
  verbodKenbaar : Bool := false
  /-- "onverminderd hetgeen omtrent openbare wegen is bepaald" -/
  openbareWeg : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5:22: mag iedereen zich op het erf begeven? -/
@[artikel "5:22"]
def Erftoegang.magBetreden (e : Erftoegang) : Bool := e.openbareWeg || !(e.afgesloten || e.schadeOfHinderMogelijk || e.verbodKenbaar)

/-- Art. 5:48: de eigenaar mag zijn erf afsluiten. Dat is gebruik van zijn eigendom, dus rechten van anderen, zoals een erfdienstbaarheid van weg of een noodweg, gaan voor (art. 5:1 lid 2). -/
@[artikel "5:48"]
def art5_48_magAfsluiten (rechtVanWegVanAnder : Bool) : Bool := Eigenaarsgebruik.vrij { strijdMetRechtVanAnder := rechtVanWegVanAnder }

/-- **Wie zijn weiland open laat, moet wandelaars dulden zolang zij geen schade doen.** Een hek of een bord is genoeg om dat te veranderen, maar niet voor een openbare weg of als de buurman een recht van weg heeft. -/
theorem art5_22_weiland : Erftoegang.magBetreden {} = true ∧ Erftoegang.magBetreden { verbodKenbaar := true } = false ∧ Erftoegang.magBetreden { afgesloten := art5_48_magAfsluiten false } = false ∧
    Erftoegang.magBetreden { afgesloten := art5_48_magAfsluiten true } = true ∧ (∀ e : Erftoegang, e.openbareWeg = true → e.magBetreden = true) := by
  refine ⟨rfl, rfl, rfl, rfl, fun e h => by simp [Erftoegang.magBetreden, h]⟩

/-- Een voorwerp of dier dat op andermans grond terechtkwam (art. 5:23). -/
@[artikel "5:23" 1]
def art5_23_moetToestaan (opzetOfGroveNalatigheid verzocht : Bool) : Bool := verzocht && !opzetOfGroveNalatigheid

/-- Art. 5:23 lid 2: de schade door het zoeken en weghalen moet worden vergoed. Tot die tijd heeft de grondeigenaar een retentierecht op het voorwerp of dier. De eigenaar daarvan is zelf de schuldenaar (`Afgifteiser.schuldenaar`). -/
@[artikel "5:23" 2]
def art5_23_retentie (schade betaald : Nat) (op : Dag) : Retentie := { openstaand := schade - betaald, vorderingOntstaan := op, inMachtSinds := op }

/-- **De buurman moet de bal laten halen, maar mag hem houden tot de vertrapte tulpen zijn betaald.** Zonder schade is er niets om de bal voor vast te houden. Ook wie de bal daarna van de eigenaar koopt, moet wachten. -/
theorem art5_23_bal (d e : Dag) (n : Nat) (h : d < e) : art5_23_moetToestaan false true = true ∧ art5_23_moetToestaan true true = false ∧
    art5_2_kanOpeisen true (.retentierecht (art5_23_retentie (n + 1) 0 d) .schuldenaar) = false ∧ art5_2_kanOpeisen true (.retentierecht (art5_23_retentie (n + 1) 0 d) (.rechthebbende e)) = false ∧ art5_2_kanOpeisen true (.retentierecht (art5_23_retentie n n d) .schuldenaar) = true := by
  simp [art5_23_moetToestaan, art5_23_retentie, art5_2_kanOpeisen, Houdtitel.geeftRecht, Retentie.werktTegen, Retentie.magOpschorten, h]

/-! ## Grond van de Staat en van openbare lichamen (art. 5:24–5:28) -/

/-- Art. 5:24: een onroerende zaak zonder andere eigenaar behoort aan de Staat. -/
@[artikel "5:24"]
def art5_24_vanStaat (o : Object) (andereEigenaar : Bool) : Bool := art3_3_onroerend o && !andereEigenaar

/-- **Grond kan niet worden toegeëigend.** Een zaak van niemand is óf van de Staat (onroerend) óf voor wie haar pakt (roerend), nooit allebei en nooit geen van beide. -/
theorem art5_24_nietToeTeEigenen (o : Object) (h : art3_2_zaak o = true) (los : Bool) :
    art5_24_vanStaat o false = !art5_4_verkrijgt o true (.inbezitneming true false los) := by
  have hz : art3_2a_zaakbepalingenGelden o = true := by simp_all [art3_2_zaak, art3_2a_zaakbepalingenGelden]
  simp [art5_24_vanStaat, art5_4_verkrijgt, Object.roerendOfDier, hz, Bezitsverkrijging.geslaagd]

/-- Wie het onderhoud van een vaarwater of openbare zaak doet, bezien vanuit één openbaar lichaam (art. 5:27 lid 2 en 5:28). -/
@[artikel "5:27" 2, artikel "5:28" 1, artikel "5:28" 2]
structure OpenbaarOnderhoud where
  /-- Dit lichaam onderhoudt nu. -/
  onderhoudt : Bool
  /-- Het nam het onderhoud over van de Staat. -/
  overgenomenVanStaat : Bool := false
  /-- Het onderhield vroeger, en de Staat of een ander openbaar lichaam nam het over. -/
  onderhieldEnOvergenomen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5:27: werkt het vermoeden dat de grond onder een openbaar vaarwater van de Staat is, tegenover dit lichaam? -/
@[artikel "5:27" 1, artikel "5:27" 2]
def art5_27_vermoedenStaatWerktTegen (o : OpenbaarOnderhoud) : Bool := !((o.onderhoudt && !o.overgenomenVanStaat) || o.onderhieldEnOvergenomen)

/-- Art. 5:28: werkt het vermoeden dat een openbare onroerende zaak van het lichaam is dat haar onderhoudt, tegenover de Staat? Lid 2 zegt "hem aan wie het onderhoud is overgenomen"; gelezen als "van wie". Voor stranden geldt het
artikel niet. -/
@[artikel "5:28" 1, artikel "5:28" 2]
def art5_28_vermoedenLichaamWerktTegenStaat (o : OpenbaarOnderhoud) (strand : Bool) : Bool := o.onderhoudt && !strand && !o.overgenomenVanStaat

/-- **Bij een vaarwater spreken de twee vermoedens elkaar tussen Staat en onderhouder nooit tegen**: het onderhoud beslist, en wie het van de Staat overnam wint er geen eigendom mee. Voor stranden vervalt het vermoeden van art. 5:28 altijd. -/
theorem art5_27_en_28 (o : OpenbaarOnderhoud) (h : o.onderhieldEnOvergenomen = false) :
    art5_28_vermoedenLichaamWerktTegenStaat o false = !art5_27_vermoedenStaatWerktTegen o ∧ art5_28_vermoedenLichaamWerktTegenStaat o true = false := by
  obtain ⟨a, b, c⟩ := o; cases a <;> cases b <;> simp_all [art5_27_vermoedenStaatWerktTegen, art5_28_vermoedenLichaamWerktTegenStaat]

/-- Gebieden waarvoor de wet zelf de Staat aanwijst (art. 5:25–5:27). -/
@[artikel "5:25", artikel "5:26", artikel "5:27" 1]
inductive Staatsgebied where
  /-- Art. 5:25: de bodem van de territoriale zee en de Waddenzee. -/
  | zeebodem
  /-- Art. 5:26: het strand tot aan de duinvoet. -/
  | strand
  /-- Art. 5:27: de grond onder openbaar vaarwater, tegenover iemand met deze onderhoudsgeschiedenis; `none`: geen openbaar lichaam. -/
  | vaarwater (tegenover : Option OpenbaarOnderhoud)
  deriving DecidableEq, Repr

/-- Art. 5:25–5:27: geldt de Staat als eigenaar? Bij de zeebodem staat dat vast, bij strand en vaarwater is het een vermoeden dat wijkt voor bewijs van het tegendeel (`bewezenAnder`). -/
@[artikel "5:25", artikel "5:26", artikel "5:27" 1, artikel "5:27" 2]
def Staatsgebied.geldtAlsVanStaat (g : Staatsgebied) (bewezenAnder : Bool) : Bool := match g with
  | .zeebodem => true
  | .strand => !bewezenAnder
  | .vaarwater t => !bewezenAnder && t.all art5_27_vermoedenStaatWerktTegen

/-- **Een badplaats kan bewijzen dat het strand van haar is; de zeebodem kan nooit van een ander zijn.** Een gemeente die een haven zelf onderhoudt, hoeft voor de haven niets te bewijzen. -/
theorem art5_26_badplaats : Staatsgebied.strand.geldtAlsVanStaat true = false ∧ Staatsgebied.strand.geldtAlsVanStaat false = true ∧ Staatsgebied.zeebodem.geldtAlsVanStaat true = true ∧
    (Staatsgebied.vaarwater (some { onderhoudt := true })).geldtAlsVanStaat false = false ∧ (Staatsgebied.vaarwater none).geldtAlsVanStaat false = true := by decide

end Wetgeving.BurgerlijkWetboek
