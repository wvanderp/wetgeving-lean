# Bevindingen: Wetboek van Strafrecht

Gevonden bij het uitwerken van de toestand van 1 januari 2024. Latere wijzigingen zijn niet nagegaan; titel XIV is per 1 juli 2024
vervangen. Tussen haakjes staat waar het in Lean is vastgelegd. Een vergelijking van strafmaxima zegt niets over de straf die een rechter
oplegt.

## Verwijzingen die niet kloppen

- **Vervallen of ontbrekende artikelen.** Art. 34 lid 3 verwijst naar art. 25, dat er niet is. Art. 77a noemt art. 24b, art. 77c noemt art. 77hh en art. 77t noemt art. 77tb; alle drie zijn vervallen. De reeksen in art. 4 en 43b lopen over vervallen artikelen heen, zoals art. 211 en 212.
- **Vervangende vrijheidsstraf bij schadevergoeding.** Art. 60a begrenst die, maar art. 36f kent haar niet meer: daar heet het gijzeling (`art60a_verschil`).
- **Het vorige lid.** Art. 192 lid 3 zondert een procespartij uit "van het vorige lid", maar dat gaat over de getuige die een afspraak met de officier van justitie heeft (`art192_lid3_verkeerdeVerwijzing`).
- **Wet bescherming bevolking.** Art. 175a verwijst naar deze ingetrokken wet.
- **Tikfout.** In art. 161 onder 3° staat "vijften jaren".

## Lijsten die niet op elkaar aansluiten

- **Jeugd en langdurig toezicht.** Art. 77a sluit art. 38v tot en met 38z niet uit voor jeugdigen, terwijl de jeugdtitel alleen art. 38v regelt (`art77a_38zNietUitgesloten`).
- **Soortgelijke misdrijven.** De recidivelijst van art. 43b mist schuldheling en schuldwitwassen, en alle zeden- en vrijheidsdelicten (`art43b_schuldheling`, `art43b_zedenOntbreken`).
- **Ontzetting bij een taakstraf.** Art. 31 noemt geen duur (`art31_taakstrafOntbreekt`).
- **Kamercommissie.** Dwang tegen een commissie uit de Kamers (art. 121a) kan geen terroristisch misdrijf zijn, dwang tegen een kamervergadering of gemeenteraad wel (`art121a_nietTerroristisch`).
- **Lekken bij een vredesmissie.** Art. 107a noemt art. 98a niet, zodat de verzwaring voor oorlogstijd daar niet werkt (`art107a_zonder98a`).
- **Beroepsverbod.** Wie traint voor terrorisme (art. 134a) kan, anders dan bij de lichtere misdrijven van titel V, niet uit zijn beroep worden ontzet (`art137h_zonder134a`).
- **Terroristische aanval op een dijk.** Art. 176a verhoogt de straf van art. 161, maar art. 176c slaat dat artikel over bij het kiesrecht (`art176c_mist161`).
- **Vals paspoort voor een aanslag.** Art. 231 lid 3 staat niet in art. 83b, art. 225 lid 3 wel (`art231_lid3_nietInArt83b`).
- **Gijzeling.** De gijzelnemer (art. 282a) kan niet uit zijn rechten worden ontzet, wie een ander van zijn vrijheid berooft (art. 282) wel (`art286_zonderGijzeling`).
- **Zware mishandeling.** Art. 305 maakt ontzetting mogelijk bij art. 301, maar niet bij het zwaardere art. 302 (`art305_zonder302`).
- **Omkoping en kiesrecht.** Een omgekochte volksvertegenwoordiger kan zijn kiesrecht niet verliezen (`omkoping_kiesrecht`).
- **Verduistering voor een aanslag.** Art. 322a verhoogt de straf voor de kassier (art. 322), niet die voor de curator (art. 323) (`art322a_zonder323`).
- **Hulpmiddelen voor een digitale aanslag.** Art. 354a noemt art. 350d niet (`art354a_zonder350d`).
- **Burgerlijke stand.** De ruime omschrijving van ambtenaar in art. 468a geldt voor art. 466–468, niet voor art. 465 (`art468a_zonder465`).
- **Dubbel aangewezen.** Art. 354a lid 2 is een terroristisch misdrijf (art. 83) en ook een misdrijf ter voorbereiding daarvan (art. 83b) (`art354a_beide`).

## Boek 1: straf en maatregel

- **Hoe lang is een jaar?** Art. 88 zegt wat een maand is, niet wat een jaar is. Met kalenderjaren is een jaar langer dan twaalf maanden.
- **Boven € 9.000 telt een boete niet meer door.** De vervangende hechtenis blijft een jaar, ook bij een miljoen (`art24c_plafond`).
- **Voorwaardelijke straf.** Bij vier jaar kan twee jaar voorwaardelijk, bij een dag meer niets (`art14a_grens`).
- **Overbodige grens.** De vier maanden in art. 22d volgen al uit de rekenregel (`art22d_maximumOverbodig`).
- **Gijzeling.** Voor een schuld aan de staat (ontneming) duurt zij tot drie keer zo lang als voor een schuld aan het slachtoffer (`gijzeling_verschil`).
- **Tbs.** Zonder geweldsmisdrijf duurt tbs met voorwaarden tot negen jaar, met verpleging tot vier (`Tbs.voorwaardenLanger`).
- **Mislukte uitlokking.** Zij wordt bestraft als het hele misdrijf, ook als poging niet strafbaar is, zoals bij mishandeling (`art46a_zwaarderZonderPoging`).
- **Samenloop.** Een derde even zwaar misdrijf voegt niets toe (`art57_verzadigd`). Zes overtredingen kunnen langer duren dan zes lichte misdrijven (`art62_geenPlafond`).
- **Jeugdigen.** Voor de vervangende jeugddetentie bij een boete ontbreekt een maximum (`art77l_zonderMaximum`). Eén gecombineerde taakstraf kan langer zijn dan twee losse (`art77m_combinatie`). Een licht misdrijf verjaart even snel als een overtreding (`jeugd_misdrijfAlsOvertreding`).

## Strafmaxima die opvallen

- **Zwaar letsel bij verkrachting.** Art. 248 lid 7 noemt art. 242 niet. Verkrachting met zwaar letsel blijft op twaalf jaar, aanranding met zwaar letsel komt op vijftien (`art248_lid7_zonder242`). Art. 250 ontbreekt in lid 7 en 8 (`art248_lid8_zonder250`).
- **Kaping van een trein.** Art. 385a lid 4 verwijst alleen naar de straf van lid 1. Met een dode staat op een vliegtuig levenslang, op een trein twaalf jaar (`kaping_trein`, `kaping_terroristisch`).
- **Dronkenschap.** Kennelijk dronken op straat lopen kost twaalf dagen hechtenis (art. 430b, tot 1 juli 2024 art. 453), dronken de orde verstoren zes (art. 426) (`dronkenschap_omgekeerd`).
- **De bewaker.** Wie een gevangene bevrijdt krijgt vier jaar, zijn bewaker drie (`art367_lichterDan191`).
- **Heling en witwassen.** Wie bewust gestolen goed onder zich heeft, pleegt opzetheling (vier jaar) en altijd ook witwassen (zes jaar) (`heling_ingehaald`). Wie de herkomst pas later ontdekt, is geen heler maar wel witwasser (`heling_latereOntdekking`).
- **Drinkwater en andere waren.** Een dodelijke vergiftiging van drinkwater levert vijftien jaar op, van verkochte waren levenslang (`art172_lichterDan174`).
- **Ronselen en trainen.** Werven voor terrorisme staat op vijf jaar en vier maanden, zelf trainen op acht jaar (`art205_lichterDan134a`). Hulp bij een digitale terroristische aanval is zwaarder dan de aanval (`art138b_lichterDanHulp`).
- **Authentieke akte.** Vervalsing voor een aanslag geeft zeven jaar, bij een gewoon geschrift acht (`art226_zonderVerhoging`).
- **Splijtstof.** Dwang door te dreigen met diefstal van splijtstof is lichter dan gewone dwang (`art284a_lichter`).
- **Slavenhandel.** Bij een dode blijft het vijftien jaar, bij mensenhandel wordt het levenslang (`slavenhandel_lichter`).
- **Hulp bij kindermoord.** De helper riskeert meer dan de moeder (`art292_medeplichtigeZwaarder`).
- **Roekeloosheid.** Bij een dode door brand of een spoorongeval tellen roekeloosheid en beroep niet, anders wel (`schuld_algemeenZwaarder`).
- **Verzekeraar.** Een verzekeraar misleiden bij het sluiten kost een jaar, gewone oplichting vier (`art327_licht`).
- **Dier, gebouw, dijk.** Vernielen kost vijf, vier en drie jaar, in die volgorde (`vernieling_volgorde`).
- **Stroperij.** Met een kruiwagen of met zijn tweeën wordt een maand drie jaar (`stroperij_sprong`).
- **Omkoping van een minister.** De minister krijgt acht jaar, zijn omkoper zes (`omkoping_politiek`). Verder zijn gever en ontvanger precies gelijk gestraft (`omkoping_spiegel`).
- **Kiesrecht.** Verkiezingsfraude haalt hoogstens achttien maanden (`verkiezingsfeiten_licht`).

## Gaten en overlap

- **Dood zonder te voorzien levensgevaar.** Bij brandstichting verhoogt een onvoorziene dode de straf niet (`art157_doodZonderLevensgevaar`); bij geweld op een luchthaven kan hij de straf zelfs verlagen (`art385d_doodZonderLevensgevaar`).
- **Aankomend ambtenaar.** Belonen is niet strafbaar, bewegen wel (`omkoping_tijdstip`).
- **Bedreiging.** Dreigen met ontvoering of gewone mishandeling is op zichzelf niet strafbaar (`bedreiging_gaten`).
- **Meldplicht.** Een voorgenomen moord moet worden gemeld, een doodslag niet, en van de zedenmisdrijven alleen verkrachting (`art136_gaten`).
- **Geslacht.** Een groep beledigen wegens geslacht valt buiten art. 137c, tot haat aanzetten valt onder art. 137d (`belediging_geslachtOntbreekt`).
- **Biometrie.** Misbruik van andermans vingerafdruk valt voor een deel tussen art. 231a en 231b (`biometrie_gat`).
- **Notariële akte.** Gereedschap om die te vervalsen valt buiten art. 234 (`art234_zonderAkte`).
- **Schuldsanering.** Verkwisting vooraf is alleen bij faillissement strafbaar (`schuldsanering_verkwisting`).
- **Online verkoop.** Structureel niet leveren is alleen strafbaar als de verkoop digitaal ging (`art326e_alleenOnline`).
- **Echtgenoten.** De uitsluiting van vervolging in art. 316 geldt ook voor diefstal met geweld en afpersing (`echtgenoot_beroving`).
- **Financieren van vernieling.** Betalen voor het vernielen van een gebouw is "financieren van terrorisme" met acht jaar, ook zonder terroristisch oogmerk; vernielen zelf kost vier (`art421_vernieling`).
- **Keten van hulp.** Art. 134a telt zelf als voorbereidend misdrijf, zodat ook hulp bij hulp strafbaar is, zonder einde (`art134a_keten`).
- **Uitkeringsfraude.** Het misdrijf van art. 227b valt altijd samen met de overtreding van art. 447d; de keuze scheelt vier jaar tegen zes maanden en twaalf jaar verjaring tegen drie (`uitkering_dubbel`).
- **Noodverordening en noodbevel.** De maxima zijn gelijk, maar het ene is een overtreding en het andere een misdrijf (`noodverordening_noodbevel`).
- **Register aan boord.** Art. 471 lid 1 onder 2° noemt voor het register van strafbare feiten art. 539u Sv, maar dat gaat over het melden van misdrijven; het register staat in art. 539v. Niet melden (art. 471a) wordt zwaarder bestraft dan het register niet bijhouden (`register_lichterDanMelding`).
- **Art. 130b** voegt niets toe aan wat al uit art. 130 volgt (`art130b_overbodig`).

## Boek 2 als geheel

- **Vrijheidsstraf en boete.** Boven zes jaar hoort altijd een boete van de vijfde categorie. Bij precies zes jaar staat er 32 keer een lagere (`boete_bijLangeStraf`).
- **Twee uitzonderingen.** Art. 378 kent alleen een boete, art. 348 noemt er geen (`boek2_uitzonderingen`).
- **Acht jaar.** Voorbereiding is strafbaar bij precies de misdrijven die twintig jaar of nooit verjaren (`voorbereiding_verjaring`).
- **Terrorisme.** Art. 83 onder 1° bevat, op samenspanning na, alleen misdrijven waarop al levenslang staat (`art83_1_levenslang`).
