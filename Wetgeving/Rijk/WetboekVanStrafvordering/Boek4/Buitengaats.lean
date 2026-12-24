import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 4, titel VIb: strafvordering buiten het rechtsgebied van een rechtbank (art. 539a–539w)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024. Tijden in uren en dagen.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Wie buiten het rechtsgebied van een rechtbank optreedt. -/
@[artikel "539b" 1, artikel "539c" 1, artikel "539c" 2]
inductive OptrederBuitengaats where
  | officier
  | opsporingsambtenaar
  /-- De commandant van een oorlogsschip of militair luchtvaartuig. -/
  | commandant
  | schipper
  | gezagvoerder
  | opvarende
  | eenIeder
  deriving DecidableEq, Repr

/-- Art. 539a: de gewone bevoegdheden gelden ook buiten het rechtsgebied, voor zover volkenrecht en interregionaal recht dat toelaten. -/
@[artikel "539a" 1, artikel "539a" 2, artikel "539a" 3]
def art539a_magUitoefenen (toegekend afwijkendGeregeld volkenrechtLaatToe : Bool) : Bool := toegekend && !afwijkendGeregeld && volkenrechtLaatToe

/-- Art. 539b lid 1 en 5: wie geen opsporingsambtenaar (of rechter) is, handelt alleen op aanwijzing van de officier, tenzij wachten niet kan. -/
@[artikel "539b" 1, artikel "539b" 5]
def art539b_zelfstandig (opsporingsambtenaar rechter aanwijzing kanNietWachten : Bool) : Bool :=
  opsporingsambtenaar || rechter || aanwijzing || kanNietWachten

/-- Wat iemand na zo'n optreden moet doen (art. 539b lid 2–4). -/
@[artikel "539b" 2, artikel "539b" 3, artikel "539b" 4]
structure Meldplicht539b where
  /-- Het feit en elke maatregel onverwijld gemeld. -/
  gemeld : Bool
  /-- Geprobeerd aanwijzingen te krijgen. -/
  aanwijzingenGezocht : Bool
  deriving DecidableEq, Repr

/-- Art. 539b lid 2–4: is aan de meldplicht voldaan? Zij geldt ook voor wie een verdachte of voorwerp overneemt, maar niet voor rechters (lid 5).
Art. 446a Sr stelt niet-nakomen strafbaar. -/
@[artikel "539b" 2, artikel "539b" 3, artikel "539b" 4, artikel "539b" 5]
def Meldplicht539b.nagekomen (m : Meldplicht539b) : Bool := m.gemeld && m.aanwijzingenGezocht

/-- Art. 539c–539e: commandant, schipper en gezagvoerder mogen bewijs verzamelen, de minister kan commandanten opsporing opdragen, en zij kunnen
verrichtingen opdragen aan hun officieren of bemanning. -/
@[artikel "539c" 1, artikel "539c" 2, artikel "539d", artikel "539e" 1, artikel "539e" 2]
def OptrederBuitengaats.magBewijsVerzamelen (officierBeslistAnders aanBoordEigenGezag : Bool) : OptrederBuitengaats → Bool
  | .commandant => !officierBeslistAnders
  | .schipper | .gezagvoerder => !officierBeslistAnders && aanBoordEigenGezag
  | .officier | .opsporingsambtenaar => true
  | _ => false

/-- Art. 539f: persoonlijk proces-verbaal, bij verhoor door schipper of gezagvoerder zo mogelijk met twee opvarenden, en onverwijld naar de officier. -/
@[artikel "539f" 1, artikel "539f" 2, artikel "539f" 3, artikel "539f" 4, artikel "539f" 5]
def art539f_inOrde (gedagtekendEnOndertekend medeOndertekendBijOpdracht opgedragen : Bool) : Bool :=
  gedagtekendEnOndertekend && (!opgedragen || medeOndertekendBijOpdracht)

/-- Het feit waarvoor wordt aangehouden (art. 539h lid 1). -/
inductive Zeefeit where
  | misdrijf
  | overtreding
  /-- Art. 435 onder 4° Sr: een valse naam opgeven. -/
  | art435onder4
  deriving DecidableEq, Repr

/-- Heeft deze persoon gezag of een opsporingstaak? -/
def OptrederBuitengaats.metGezag : OptrederBuitengaats → Bool
  | .officier | .opsporingsambtenaar | .commandant | .schipper | .gezagvoerder => true
  | .opvarende | .eenIeder => false

/-- **Art. 539g–539h: wie mag aanhouden?** Bij heterdaad op een misdrijf iedereen; op een overtreding en buiten heterdaad alleen wie gezag of een
opsporingstaak heeft. -/
@[artikel "539g", artikel "539h" 1, artikel "539h" 2]
def art539h_aanhouden (heterdaad : Bool) (feit : Zeefeit) (o : OptrederBuitengaats) : Bool :=
  if heterdaad then feit == .misdrijf || o.metGezag else feit != .overtreding && o.metGezag

/-- **Buitengaats mag een kapitein ook zonder heterdaad aanhouden voor elk misdrijf**, zonder bevel van een officier; aan land mag dat alleen bij
misdrijven met voorlopige hechtenis en op bevel (art. 54). -/
theorem art539h_kapitein : art539h_aanhouden false .misdrijf .schipper = true ∧ art539h_aanhouden false .misdrijf .opvarende = false := by decide

/-- Aan wie de aangehoudene onverwijld wordt overgeleverd (art. 539i). -/
@[artikel "539i"]
def art539i_naar (officierAanwezig opsporingsambtenaarAanwezig aanBoord : Bool) (o : OptrederBuitengaats) : List OptrederBuitengaats :=
  if officierAanwezig then [.officier]
  else match o with
    | .commandant | .schipper | .gezagvoerder => if opsporingsambtenaarAanwezig then [.opsporingsambtenaar] else []
    | .opvarende => if aanBoord then [.schipper, .gezagvoerder] else [.opsporingsambtenaar, .commandant]
    | .eenIeder => [.opsporingsambtenaar, .commandant]
    | .officier | .opsporingsambtenaar => []

/-- Art. 539j: verhoor op bevel van de officier, anders door een opsporingsambtenaar, en bij zijn afwezigheid door commandant, schipper of gezagvoerder;
ook dan hoeft de verdachte niet te antwoorden (art. 29). -/
@[artikel "539j" 1, artikel "539j" 2, artikel "539j" 3, artikel "539j" 4]
def art539j_magVerhoren (opsporingsambtenaarAanwezig : Bool) : OptrederBuitengaats → Bool
  | .officier | .opsporingsambtenaar => true
  | .commandant | .schipper | .gezagvoerder => !opsporingsambtenaarAanwezig
  | _ => false

/-- Art. 539k lid 1: zes uur ophouden, waarbij de uren tussen middernacht en negen uur niet tellen. `start`: het uur van de dag; uitkomst: het aantal
klokuren tot het maximum. -/
@[artikel "539k" 1]
def art539k_klokuren (start : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _ + 1 => 0
  | stappen + 1, rest + 1 => 1 + art539k_klokuren (start + 1) stappen (if start % 24 < 9 then rest + 1 else rest)

/-- Aangehouden om tien uur 's avonds: twee uur voor middernacht, negen uur nacht, en nog vier uur: vijftien klokuren. -/
theorem art539k_avond : art539k_klokuren 22 48 6 = 15 := by decide

/-- Art. 539k lid 2 en 3: langer kan bij een uitvoerbaar bevel, of bij een misdrijf van vier jaar of meer waarvoor voorlopige hechtenis kan; de officier
beslist, en als wachten niet kan ook de kapitein of opsporingsambtenaar. -/
@[artikel "539k" 2, artikel "539k" 3]
def art539k_langer (bevelUitvoerbaar vierJaarOfMeer voorlopigeHechtenisMogelijk : Bool) : Bool :=
  bevelUitvoerbaar || (vierJaarOfMeer && voorlopigeHechtenisMogelijk)

/-- Art. 539l lid 1–5: na het besluit vordert de officier bewaring, of hij laat de verdachte vrij; bij een luchtvaartuig kan hij overdracht aan de staat
van landing bevelen. Wordt de bewaring afgewezen, dan volgt vrijlating. -/
@[artikel "539l" 1, artikel "539l" 2, artikel "539l" 3, artikel "539l" 4, artikel "539l" 5]
def art539l_vrijlaten (bewaringAfgewezen grondVervallen : Bool) : Bool := bewaringAfgewezen || grondVervallen

/-- Art. 539l lid 6: zonder bericht van een bevel moet hij uiterlijk na achttien dagen vrij. -/
@[artikel "539l" 6]
def art539l_vastTotEnMet (aanhouding : Dag) : Dag := aanhouding + 18

/-- **Op zee kan iemand achttien dagen vastzitten zonder dat een rechter hem heeft gezien**, tegenover hoogstens drie dagen en achttien uur aan land
(art. 59a lid 1). De rechter-commissaris beslist wel over de vordering, maar de verdachte mag zich dan laten vertegenwoordigen (art. 539l lid 4). -/
theorem art539l_langerDanAanLand (aanhouding : Nat) : (aanhouding + 4 : Nat) < art539l_vastTotEnMet aanhouding := by
  show aanhouding + 4 < aanhouding + 18; omega

/-- Art. 539m: met een bevel zo spoedig mogelijk naar de officier; anders mag dat als het schip naar Nederland onderweg is of ophouden elders niet
gaat. -/
@[artikel "539m" 1, artikel "539m" 2]
def art539m_overleveren (bevelUitvoerbaar opWegNaarNederland eldersOndoenlijk : Bool) : Bool := bevelUitvoerbaar || opWegNaarNederland || eldersOndoenlijk

/-- Art. 539n en 539o: alleen noodzakelijke beperkingen, contact met een raadsman; onderzoek aan lichaam en kleding op bevel van de officier, of zonder
opsporingsambtenaar ook door de kapitein. -/
@[artikel "539n" 1, artikel "539n" 2, artikel "539n" 3, artikel "539o" 1, artikel "539o" 2]
def art539n_beperking (volstrektNoodzakelijk : Bool) : Bool := volstrektNoodzakelijk

/-- Art. 539p en 539q: beslag door opsporingsambtenaren altijd, door commandant, schipper of gezagvoerder bij heterdaad als er geen is; de officier kan
teruggave gelasten. -/
@[artikel "539p" 1, artikel "539p" 2, artikel "539p" 3, artikel "539q"]
def art539p_beslag (heterdaad opsporingsambtenaarAanwezig : Bool) : OptrederBuitengaats → Bool
  | .officier | .opsporingsambtenaar => true
  | .commandant | .schipper | .gezagvoerder => heterdaad && !opsporingsambtenaarAanwezig
  | _ => false

/-- Art. 539r: inzage van bescheiden, behalve voor geheimhouders; art. 539s: overal toegang voor zover nodig, zonder machtiging voor een woning. De
gezagvoerder van een luchtvaartuig staat niet in art. 539s. -/
@[artikel "539r" 1, artikel "539r" 2, artikel "539s" 1, artikel "539s" 2]
def art539s_betreden (nodig : Bool) : OptrederBuitengaats → Bool
  | .opsporingsambtenaar => nodig
  | .commandant | .schipper => nodig
  | _ => false

/-- Art. 539t: de gezagvoerder kan een inzittende overdragen bij een vermoedelijk misdrijf aan boord van vier jaar of meer. -/
@[artikel "539t"]
def art539t_overdragen (aanBoordBegaan vierJaarOfMeer : Bool) : Bool := aanBoordBegaan && vierJaarOfMeer

/-- Een misdrijf aan boord, voor de meldplicht van de schipper (art. 539u lid 1). -/
@[artikel "539u" 1]
structure MisdrijfAanBoord where
  veiligheidInGevaar : Bool
  doodOfZwaarLetsel : Bool
  deriving DecidableEq, Repr

/-- Art. 539u: moet de schipper dit misdrijf onverwijld melden? Ook op een aangewezen installatie ter zee. -/
@[artikel "539u" 1, artikel "539u" 2, artikel "539u" 3]
def MisdrijfAanBoord.melden (m : MisdrijfAanBoord) : Bool := m.veiligheidInGevaar || m.doodOfZwaarLetsel

/-- Art. 539v: de schipper van een Nederlands schip houdt een genummerd register bij: meldplichtige misdrijven, eigen optreden, en wat een opvarende of
hijzelf wil laten opnemen; ter inzage voor opsporingsambtenaren. -/
@[artikel "539v" 1, artikel "539v" 2, artikel "539v" 3, artikel "539v" 4, artikel "539v" 5]
def art539v_inRegister (m : MisdrijfAanBoord) (zelfOpgetreden doorOpvarendeVerlangd schipperWenst : Bool) : Bool :=
  m.melden || zelfOpgetreden || doorOpvarendeVerlangd || schipperWenst

/-- **Een verkrachting aan boord hoeft de schipper niet uit zichzelf te melden** als er geen zwaar letsel is en het schip niet in gevaar komt; zij komt
wel in het register als een opvarende dat verlangt. -/
theorem art539u_grens : (⟨false, false⟩ : MisdrijfAanBoord).melden = false ∧ art539v_inRegister ⟨false, false⟩ false true false = true := by decide

/-- Art. 539w: de schipper laat een bevoegde ambtenaar aan en van boord; die staat niet onder zijn gezag. -/
@[artikel "539w" 1, artikel "539w" 2]
def art539w_onderGezag (rechtmatigeAmbtsuitoefening : Bool) : Bool := !rechtmatigeAmbtsuitoefening

end Wetgeving.WetboekVanStrafvordering
