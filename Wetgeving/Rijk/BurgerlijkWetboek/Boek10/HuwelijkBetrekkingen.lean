import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.HuwelijkseVoorwaarden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Algemeen

/-!
# Burgerlijk Wetboek Boek 10, titel 3, afdeling 2 en 3: de echtgenoten onderling en hun vermogen (art. 10:34a t/m 10:53)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

Afdeling 2 gaat over de persoonlijke betrekkingen die niet onder Verordening (EU) 2016/1103 vallen, afdeling 3 vult die verordening aan. De
verordening staat niet in Lean; welk recht zij aanwijst, is invoer. De Wet verevening pensioenrechten bij scheiding heeft nog geen regels.

Gekozen lezingen:
- Art. 10:35 lid 2 onder a: "een gemeenschappelijke nationaliteit": elke gedeelde nationaliteit mag worden gekozen. De beperking van art. 10:37
  (bij meer dan een gedeelde geen) geldt alleen "voor de toepassing van artikel 36".
- Art. 10:45 en 10:79: "vreemd recht" is ieder ander recht dan het Nederlandse.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Gedeelde aanknopingen, ook voor de titels 4 en 5 -/

/-- De nationaliteit die twee personen gemeen hebben, als het er precies een is. Art. 10:37, 10:92 lid 2, 10:97 lid 2 en 10:99 lid 3: ongeacht andere
nationaliteiten; "meer dan een gemeenschappelijke nationaliteit" telt als geen. -/
@[artikel "10:37"]
def gemeenschappelijkeNationaliteit (a b : Nationaliteiten) : Option Staat :=
  match (a.staten.filter (b.staten.contains ·)).eraseDups with
  | [s] => some s
  | _ => none

/-- De staat "waar zij elk hun gewone verblijfplaats hebben": beiden in dezelfde staat. -/
def gemeenschappelijkeVerblijfplaats (a b : Nationaliteiten) : Option Staat :=
  a.verblijfplaats.filter (b.verblijfplaats == some ·)

/-- Art. 10:37: een gedeelde nationaliteit telt ook als een van beiden er nog een heeft; twee gedeelde tellen als geen. -/
theorem art10_37_nationaliteit :
    gemeenschappelijkeNationaliteit { staten := ["A", "B"] } { staten := ["B", "C"] } = some "B" ∧
    gemeenschappelijkeNationaliteit { staten := ["A", "B"] } { staten := ["B", "A"] } = none ∧
    gemeenschappelijkeNationaliteit { staten := ["A"] } { staten := ["C"] } = none := by decide

/-! ## Afdeling 2: de persoonlijke rechtsbetrekkingen (art. 10:34a t/m 10:38) -/

/-- Art. 10:34a en 10:35 lid 1: deze afdeling gaat alleen over betrekkingen die niet onder Verordening (EU) 2016/1103 vallen.
`onderVerordening`: invoer. -/
@[artikel "10:34a"]
def art10_34a_valtOnderAfdeling (onderVerordening : Bool) : Bool := !onderVerordening

/-- Wat onder de verordening valt, krijgt in deze afdeling geen recht. -/
theorem art10_34a_uitsluiting : art10_34a_valtOnderAfdeling true = false ∧ art10_34a_valtOnderAfdeling false = true := by decide

/-- Art. 10:35 lid 2: mag dit recht worden aangewezen? Een recht van een gedeelde nationaliteit, of van de staat waar zij elk hun gewone
verblijfplaats hebben. -/
@[artikel "10:35" 2]
def art10_35_lid2_toegelaten (a b : Nationaliteiten) (keuze : Staat) : Bool :=
  (a.staten.contains keuze && b.staten.contains keuze) || gemeenschappelijkeVerblijfplaats a b == some keuze

/-- Art. 10:35 lid 3: de vorm is goed als de vormvoorschriften voor een keuze van huwelijksvermogensrecht in acht zijn genomen (invoer). -/
@[artikel "10:35" 3]
def art10_35_lid3_vormGoed (vormVanVermogenskeuze : Bool) : Bool := vormVanVermogenskeuze

/-- Art. 10:36: zonder aanwijzing het recht van de gemeenschappelijke nationaliteit (art. 10:37), anders van de gedeelde verblijfsstaat, anders
van de staat waarmee zij het nauwst zijn verbonden (invoer). -/
@[artikel "10:36"]
def art10_36_recht (a b : Nationaliteiten) (nauwst : Staat) : Staat :=
  (gemeenschappelijkeNationaliteit a b <|> gemeenschappelijkeVerblijfplaats a b).getD nauwst

/-- Art. 10:35 en 10:36: het recht dat de persoonlijke betrekkingen beheerst: een geldige aanwijzing, anders art. 10:36. -/
@[artikel "10:35" 1, artikel "10:36"]
def art10_35_recht (a b : Nationaliteiten) (nauwst : Staat) (aanwijzing : Option (Staat × Bool)) : Staat :=
  match aanwijzing with
  | some (s, vorm) =>
    if art10_35_lid2_toegelaten a b s && art10_35_lid3_vormGoed vorm then s else art10_36_recht a b nauwst
  | none => art10_36_recht a b nauwst

/-- **Nationaliteit gaat voor verblijfplaats, en die voor de nauwste band.** Twee gedeelde nationaliteiten tellen niet mee. -/
theorem art10_36_volgorde :
    art10_36_recht { staten := ["A"], verblijfplaats := some "C" } { staten := ["A"], verblijfplaats := some "C" } "N" = "A" ∧
    art10_36_recht { staten := ["A"], verblijfplaats := some "C" } { staten := ["B"], verblijfplaats := some "C" } "N" = "C" ∧
    art10_36_recht { staten := ["A", "B"], verblijfplaats := some "C" } { staten := ["A", "B"], verblijfplaats := some "C" } "N" = "C" ∧
    art10_36_recht { staten := ["A"], verblijfplaats := some "C" } { staten := ["B"], verblijfplaats := some "D" } "N" = "N" := by decide

/-- **Aanwijzen kan elke gedeelde nationaliteit of de gedeelde verblijfsstaat, niet een derde recht, en niet in de verkeerde vorm.** Wie twee
nationaliteiten deelt, mag ze allebei kiezen, terwijl zij bij art. 10:36 geen van beide tellen. -/
theorem art10_35_keuze :
    let a : Nationaliteiten := { staten := ["A", "B"], verblijfplaats := some "C" }
    let b : Nationaliteiten := { staten := ["A", "B"], verblijfplaats := some "C" }
    art10_35_recht a b "N" (some ("B", true)) = "B" ∧ art10_35_recht a b "N" (some ("C", true)) = "C" ∧
    art10_35_recht a b "N" (some ("D", true)) = "C" ∧ art10_35_recht a b "N" (some ("B", false)) = "C" ∧
    art10_35_lid2_toegelaten { staten := ["A"] } { staten := ["B"] } "A" = false := by decide

/-- Art. 10:38: een ander recht door een aanwijzing of door een wijziging van omstandigheden geldt vanaf het tijdstip daarvan, niet terug. -/
@[artikel "10:38"]
def art10_38_recht (oud nieuw : Staat) (wijziging op : Dag) : Staat := if wijziging ≤ op then nieuw else oud

/-- Voor de wijziging blijft het oude recht gelden; vanaf de dag van de wijziging het nieuwe. -/
theorem art10_38_geenTerugwerking (oud nieuw : Staat) (d : Dag) :
    art10_38_recht oud nieuw (d + 1) d = oud ∧ art10_38_recht oud nieuw d d = nieuw := by
  simp [art10_38_recht, show ¬ d + 1 ≤ d from Nat.not_succ_le_self d]

/-! ## Afdeling 3: het huwelijksvermogensrecht (art. 10:42 t/m 10:53) -/

/-- Art. 10:42: deze afdeling vult Verordening (EU) 2016/1103 aan; de verordening gaat voor (art. 10:1). `verordening`: wat zij over dit punt
bepaalt, `none` als zij het niet regelt. -/
@[artikel "10:42" 1, artikel "10:42" 2]
def art10_42_aanvulling {α : Type} (verordening : Option α) (afdeling : α) : α := art10_1_voorrang verordening afdeling

/-- De verordening gaat voor; de afdeling telt alleen waar zij zwijgt. -/
theorem art10_42_verordeningVoor : art10_42_aanvulling (some "V") "A" = "V" ∧ art10_42_aanvulling none "A" = "A" := by decide

/-- Art. 10:45: wie vermogensrecht van een vreemde staat heeft, kan een notariële akte met die verklaring laten inschrijven in het register van
art. 1:116. `none`: het recht is Nederlands, dus niet in te schrijven. -/
@[artikel "10:45"]
def art10_45_register (vermogensrecht : Staat) (voltrokkenIn : Option WetOpDeRechterlijkeIndeling.Gemeente) (volgensAmvb : Option String) :
    Option Goederenregisterplaats :=
  if vermogensrecht = nederland then none else art1_116_register voltrokkenIn volgensAmvb

/-- **Alleen vreemd vermogensrecht wordt ingeschreven, en op de plaats van art. 1:116:** buiten Nederland getrouwd is dat de rechtbank in
Den Haag. -/
theorem art10_45_buitenland (r : Staat) (h : r ≠ nederland) :
    art10_45_register r none none = some (.griffie .denHaag) ∧ art10_45_register nederland none none = none := by
  simp [art10_45_register, h, art1_116_register]

/-- Art. 10:47: door het recht van het land van ligging kreeg een echtgenoot op een goed in het buitenland meer dan onder het recht van de
verordening. De ander kan dat verrekend of vergoed vorderen, bij de afrekening wegens einde of wijziging van het vermogensregime. Uitkomst:
hoeveel voordeel er te verrekenen is; de wet noemt geen bedrag, dit is het verschil. -/
@[artikel "10:47"]
def art10_47_voordeel (genoten volgensVerordening : Nat) (afrekening : Bool) : Nat :=
  if afrekening then genoten - volgensVerordening else 0

/-- **Alleen het te veel genotene, en alleen bij de afrekening.** -/
theorem art10_47_alleenTeveel : art10_47_voordeel 100 60 true = 40 ∧ art10_47_voordeel 60 100 true = 0 ∧ art10_47_voordeel 100 60 false = 0 := by decide

/-- Art. 10:51 lid 1: het recht op een deel van de pensioenrechten volgt het huwelijksvermogensrecht. Art. 1 lid 7 van de Wet verevening
pensioenrechten bij scheiding gaat voor; wat dat lid bepaalt, is invoer (`wvps`). -/
@[artikel "10:51" 1]
def art10_51_pensioenrecht (vermogensrecht : Staat) (wvps : Option Staat) : Staat := wvps.getD vermogensrecht

vereist WetVereveningPensioenrechtenBijScheiding art "1" lid 7 voor art10_51_pensioenrecht omdat "behoudens dat lid volgt het pensioenrecht het huwelijksvermogensrecht"

/-- Art. 10:51 lid 2: lid 1 geldt voor de verevening als zij na 1 maart 2001 van tafel en bed zijn gescheiden of het huwelijk na die dag is
ontbonden. -/
@[artikel "10:51" 2]
def art10_51_lid2_geldt (gescheidenOfOntbonden : Datum) : Bool := decide ((⟨2001, 3, 1⟩ : Datum).nr < gescheidenOfOntbonden.nr)

/-- Op 1 maart 2001 zelf nog niet, een dag later wel. -/
theorem art10_51_grens : art10_51_lid2_geldt ⟨2001, 3, 1⟩ = false ∧ art10_51_lid2_geldt ⟨2001, 3, 2⟩ = true := by decide

/-- **Nederlands vermogensrecht brengt verevening mee, tenzij de Wet verevening iets anders zegt.** -/
theorem art10_51_volgt (v w : Staat) : art10_51_pensioenrecht v none = v ∧ art10_51_pensioenrecht v (some w) = w := ⟨rfl, rfl⟩

/-- Art. 10:53: een aanwijzing (of wijziging) van voor 1 september 1992 is niet ongeldig op de enkele grond dat de wet haar toen niet regelde.
Behalve als het Haags Huwelijksgevolgenverdrag 1905 op het regime van toepassing was en de aanwijzing voor 23 augustus 1977 is gedaan. `true`:
die grond mag niet worden gebruikt. -/
@[artikel "10:53"]
def art10_53_gebrekHelptNiet (gedaan : Datum) (verdrag1905 : Bool) : Bool :=
  decide (gedaan.nr < (⟨1992, 9, 1⟩ : Datum).nr) && !(verdrag1905 && decide (gedaan.nr < (⟨1977, 8, 23⟩ : Datum).nr))

/-- De uitzondering vraagt beide: het verdrag van 1905 én een aanwijzing voor 23 augustus 1977. -/
theorem art10_53_grenzen :
    art10_53_gebrekHelptNiet ⟨1992, 8, 31⟩ false = true ∧ art10_53_gebrekHelptNiet ⟨1992, 9, 1⟩ false = false ∧
    art10_53_gebrekHelptNiet ⟨1977, 8, 22⟩ true = false ∧ art10_53_gebrekHelptNiet ⟨1977, 8, 23⟩ true = true ∧
    art10_53_gebrekHelptNiet ⟨1977, 8, 22⟩ false = true := by decide

end Wetgeving.BurgerlijkWetboek
